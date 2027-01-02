import FiveG.Amf.BroadcastTypes

/-! The data types of the service of the AMF for multicast MBS sessions, Namf_MBSCommunication (29.518 6.6.6). The rows come from the tables of each clause. -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (TypeBook has)

/-! ## Circumstances -/

/-- The AMF could not bring the N2 message to the NG-RAN node. -/
def n2NotDelivered : String := "the AMF cannot deliver the N2 message to the NG-RAN node"
/-- The request for the transfer had this attribute. -/
def transferHad (field : String) : String := "the request for the transfer had the attribute " ++ field

/-! ## Tables -/

def multicastEnumerations : List CommonEnumeration := (commEnumerations.filter (·.name == "N2InformationTransferResult")) ++ [
  ⟨"MbsNgapIeType", "6.6.6.3.3", [("MBS_SES_ACT_REQ", "Multicast Session Activation Request Transfer"), ("MBS_SES_DEACT_REQ", "Multicast Session Deactivation Request Transfer"), ("MBS_SES_UPD_REQ", "Multicast Session Update Request Transfer")]⟩,
  ⟨"RanFailureIndication", "6.6.6.3.4", [("NG_RAN_FAILURE_WITHOUT_RESTART", "the NG-RAN node failed without a restart"), ("NG_RAN_NOT_REACHABLE", "the AMF cannot reach the NG-RAN node to send it the N2 message")]⟩]
def multicastObjects : List CommonType := [
  ⟨"MbsN2MessageTransferReqData", "6.6.6.2.2", [
    need "mbsSessionId" (one "MbsSessionId") "the MBS session of the N2 information", offer "areaSessionId" (one "AreaSessionId") "the area session" [[locationDependent]],
    need "n2MbsSmInfo" (one "N2MbsSmInfo") "the N2 information for the NG-RAN nodes that serve the session", supportedFeaturesRow, free "ranNodeIdList" (many "GlobalRanNodeId") "the NG-RAN nodes to which the N2 message goes",
    free "notifyUri" (one "Uri") "where failures at a node of ranNodeIdList are notified", free "notifyCorrelationId" words "the correlation identity of the notifications"], []⟩,
  ⟨"MbsN2MessageTransferRspData", "6.6.6.2.3", [need "result" (one "N2InformationTransferResult") "the result of the transfer at the AMF", supportedFeaturesRow, free "failureList" (many "RanFailure") "the failures of the N2 procedure"], []⟩,
  ⟨"N2MbsSmInfo", "6.6.6.2.4", [need "ngapIeType" (one "MbsNgapIeType") "the NGAP element in the binary part", need "ngapData" (one "RefToBinaryData") "the binary part with the NGAP data"], []⟩,
  ⟨"Notification", "6.6.6.2.5", [
    need "mbsSessionId" (one "MbsSessionId") "the MBS session", cond "areaSessionId" (one "AreaSessionId") "the area session" [[transferHad "areaSessionId"]], need "failureList" (many "RanFailure") "the failures of the N2 procedure",
    cond "notifyCorrelationId" words "the correlation identity that the request gave" [[transferHad "notifyCorrelationId"]]], []⟩,
  ⟨"RanFailure", "6.6.6.2.6", [
    need "ranId" (one "GlobalRanNodeId") "the NG-RAN node", loose "ranFailureCause" (one "NgApCause") "the NGAP cause that the NG-RAN gave", cond "ranFailureIndication" (one "RanFailureIndication") "why the AMF could not deliver the message" [[n2NotDelivered]]],
    [.oneOnly ["ranFailureCause", "ranFailureIndication"]]⟩]
def multicastBook : TypeBook := { enumerations := multicastEnumerations, objects := multicastObjects }

/-- Every type that a table mentions is in the book or among the common types, and no name stands twice. -/
example : multicastBook.mentioned.all (fun t => multicastBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : multicastBook.names.eraseDups.length = multicastBook.names.length := by decide +kernel

end FiveG.Amf
