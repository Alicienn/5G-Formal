import FiveG.Amf.LocationTypes

/-! The data types of the service of the AMF for broadcast MBS sessions, Namf_MBSBroadcast (29.518 6.5.6).
The rows come from the tables of each clause. `ranId` in the N2 information is mandatory in its table, and optional in the OpenAPI file, which wins: it is asked for in the messages that its description lists. Two values of `OperationStatus` begin with a space in the table, and not in the OpenAPI file, which is followed. -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (TypeBook has saysTrue gives lists notSo)

/-! ## Circumstances -/

def localSession : String := "the MBS session is a local one"
def locationDependent : String := "the MBS session depends on the location"
def allRanAnswered : String := "the AMF received the answers of all the NG-RAN nodes concerned"
/-- The N2 information goes from the AMF to the consumer, or answers a notification. -/
def namesItsRan : String := "the N2 information is in an answer to the consumer, in a notification, or in the answer to a notification"
def someRanSilent : String := "the maximum response time of the request ran out before all the NG-RAN nodes answered"
def n2MbsList : CommonAttribute := free "n2MbsSmInfoList" (.listFrom 1 (some 10) (one "N2MbsSmInfo")) "the N2 information for the management of the MBS session"
def mbsSessionRow : CommonAttribute := need "mbsSessionId" (one "MbsSessionId") "the MBS session"
def dependentArea : CommonAttribute := cond "areaSessionId" (one "AreaSessionId") "the area session" [[locationDependent]]

/-! ## Tables -/

def broadcastEnumerations : List CommonEnumeration := [
  ⟨"OperationStatus", "6.5.6.3.3", [("MBS_SESSION_START_COMPLETE", "the start of the session is complete: all the NG-RAN nodes answered"), ("MBS_SESSION_START_INCOMPLETE", "the start of the session is incomplete: the response time ran out before all the NG-RAN nodes answered"),
    ("MBS_SESSION_UPDATE_COMPLETE", "the update of the session is complete: all the NG-RAN nodes answered"), ("MBS_SESSION_UPDATE_INCOMPLETE", "the update of the session is incomplete: the response time ran out before all the NG-RAN nodes answered")]⟩,
  ⟨"NgapIeType", "6.5.6.3.4", [("MBS_SES_REQ", "MBS Session Setup or Modification Request Transfer"), ("MBS_SES_RSP", "MBS Session Setup or Modification Response Transfer"), ("MBS_SES_FAIL", "MBS Session Setup or Modification Failure Transfer"),
    ("MBS_SES_REL_RSP", "MBS Session Release Response Transfer"), ("BC_TRA_REQ", "Broadcast Transport Request Transfer"), ("BC_TRA_RSP", "Broadcast Transport Response Transfer"), ("BC_TRA_FAIL", "Broadcast Transport Failure Transfer")]⟩,
  ⟨"OpEventType", "6.5.6.3.5", [("AMF_CHANGE", "the AMF took over the session"), ("NG_RAN_EVENT", "something happened at an NG-RAN node of the session")]⟩,
  ⟨"NgranFailureIndication", "6.5.6.3.6", [("NG_RAN_RESTART_OR_START", "the NG-RAN node started or restarted"), ("NG_RAN_FAILURE_WITHOUT_RESTART", "the NG-RAN node failed without a restart"),
    ("NG_RAN_NOT_REACHABLE", "the AMF could not reach the NG-RAN node to set up, modify or release the session"), ("NG_RAN_REQUIRED_RELEASE", "the NG-RAN node asked for the release of the session in it")]⟩]
def broadcastObjects : List CommonType := [
  ⟨"ContextCreateReqData", "6.5.6.2.2", [
    mbsSessionRow, cond "mbsServiceArea" (one "MbsServiceArea") "the service area of the session" [[localSession]],
    cond "mbsServiceAreaInfoList" (many "MbsServiceAreaInfo") "the service areas of the session with their area session identities" [[locationDependent]], need "n2MbsSmInfo" (one "N2MbsSmInfo") "the N2 information for the management of the MBS session",
    need "notifyUri" (one "Uri") "where changes of the status of the context are notified", free "maxResponseTime" (one "DurationSec") "the longest time until the consumer hears of the completion", need "snssai" (one "Snssai") "the slice of the session",
    free "mbsmfId" (one "NfInstanceId") "the instance of the MB-SMF", free "mbsmfServiceInstId" words "the service instance in the MB-SMF",
    free "associatedSessionId" (one "AssociatedSessionId") "what ties the sessions that bring the same content through several core networks"], [.oneOnly ["mbsServiceArea", "mbsServiceAreaInfoList"]]⟩,
  ⟨"ContextCreateRspData", "6.5.6.2.3", [mbsSessionRow, n2MbsList, cond "operationStatus" (one "OperationStatus") "the status of the start of the session" [[allRanAnswered]]], []⟩,
  ⟨"ContextStatusNotification", "6.5.6.2.4", [
    mbsSessionRow, dependentArea, n2MbsList,
    cond "operationStatus" (one "OperationStatus") "the status of the start or the update of the session" [["the consumer asked to establish or to update the context", allRanAnswered], ["the consumer asked to establish or to update the context", someRanSilent]],
    free "operationEvents" (many "OperationEvent") "what happened to the session", cond "releasedInd" .onlyTrue "the session was released in the AMF" [["the AMF released the context because all the NG-RAN nodes of the session asked for it"]]], []⟩,
  ⟨"ContextUpdateReqData", "6.5.6.2.5", [
    offer "mbsServiceArea" (one "MbsServiceArea") "the service area of the session" [[notSo locationDependent]], offer "mbsServiceAreaInfoList" (many "MbsServiceAreaInfo") "the service areas of the session with their area session identities" [[localSession], [locationDependent]],
    free "n2MbsSmInfo" (one "N2MbsSmInfo") "the N2 information for the management of the MBS session", free "ranIdList" (many "GlobalRanNodeId") "the NG-RAN nodes where alone the session is updated",
    offer "noNgapSignallingInd" .onlyTrue "the AMF may leave out the NGAP signalling" [["an alternative AMF is selected after the failure of an AMF"]], free "notifyUri" (one "Uri") "where changes of the status of the context are notified",
    free "maxResponseTime" (one "DurationSec") "the longest time until the consumer hears of the completion", free "n2MbsInfoChangeInd" .flagValue "whether the content of the N2 information changed"], [.neverBoth "mbsServiceArea" "mbsServiceAreaInfoList"]⟩,
  ⟨"ContextUpdateRspData", "6.5.6.2.6", [n2MbsList, cond "operationStatus" (one "OperationStatus") "the status of the update of the session" [[allRanAnswered]]], []⟩,
  ⟨"N2MbsSmInfo", "6.5.6.2.7", [
    need "ngapIeType" (one "NgapIeType") "the NGAP element in the binary part", need "ngapData" (one "RefToBinaryData") "the binary part with the NGAP data",
    { name := "ranId", form := one "GlobalRanNodeId", says := "the gNB that made the N2 information, or to which it goes", optional := true, needed := [[namesItsRan]] }], []⟩,
  ⟨"OperationEvent", "6.5.6.2.8", [
    need "opEventType" (one "OpEventType") "the type of the event", cond "amfId" (one "NfInstanceId") "the AMF that sends the notification" [[gives "AMF_CHANGE" "opEventType"]],
    cond "ngranFailureEventList" (many "NgranFailureEvent") "the failures of NG-RAN nodes" [[gives "NG_RAN_EVENT" "opEventType"]]], []⟩,
  ⟨"NgranFailureEvent", "6.5.6.2.9", [need "ngranId" (one "GlobalRanNodeId") "the NG-RAN node", need "ngranFailureIndication" (one "NgranFailureIndication") "what failed at the NG-RAN node"], []⟩,
  ⟨"ContextStatusNotificationResponse", "6.5.6.2.10", [mbsSessionRow, dependentArea, n2MbsList], []⟩]
def broadcastBook : TypeBook := { enumerations := broadcastEnumerations, objects := broadcastObjects }

/-- Every type that a table mentions is in the book or among the common types, and no name stands twice. -/
example : broadcastBook.mentioned.all (fun t => broadcastBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : broadcastBook.names.eraseDups.length = broadcastBook.names.length := by decide +kernel

end FiveG.Amf
