import FiveG.Amf.ExposureMeanings
import FiveG.SmPolicy.Shared

/-! The data types of the service of the AMF for broadcast MBS sessions: what their objects have, what their flags, their values and the absence of a status mean, and what the MB-SMF and the AMF do with them (29.518 6.5.6). The methods, the errors, the binary data, the features and the security are with those of the other services, in the files whose names start with `Exposure`. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead meaningsIn holdsIn rowsIn saysTrue gives has lists notSo feature PolicyMeaning)
open FiveG.SmPolicy (valuesAlong hasAlong)

/-- Every object of the types for broadcast MBS sessions is as its table says (`broadcastObjects`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfBroadcastSessionsHaveTheirAttributes : Rule (CommonValue "objects of broadcast sessions have their attributes") where
  sources := [⟨"29.518", "6.5.6.2.2"⟩, ⟨"29.518", "6.5.6.2.3"⟩, ⟨"29.518", "6.5.6.2.4"⟩, ⟨"29.518", "6.5.6.2.5"⟩, ⟨"29.518", "6.5.6.2.6"⟩, ⟨"29.518", "6.5.6.2.7"⟩, ⟨"29.518", "6.5.6.2.8"⟩,
    ⟨"29.518", "6.5.6.2.9"⟩, ⟨"29.518", "6.5.6.2.10"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf broadcastObjects
  demands x := broadcastBook.fitsType x.type x.value
  respected := { type := "ContextCreateReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"notifyUri\":\"https://mbsmf1.example.com/n\",\"snssai\":{\"sst\":1}}" }
  broken := { type := "ContextCreateReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"notifyUri\":\"https://mbsmf1.example.com/n\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfBroadcastSessionsHaveTheirAttributes.watch : Watch objectsOfBroadcastSessionsHaveTheirAttributes where read := broadcastValues "objects of broadcast sessions have their attributes"

/-- In the types for broadcast MBS sessions, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `broadcastObjects`). -/
abbrev neededAttributesOfBroadcastSessionsAreGiven : Rule (CommonValue "needed attributes of broadcast sessions are given") where
  sources := [⟨"29.518", "6.5.6.2.2"⟩, ⟨"29.518", "6.5.6.2.3"⟩, ⟨"29.518", "6.5.6.2.4"⟩, ⟨"29.518", "6.5.6.2.6"⟩, ⟨"29.518", "6.5.6.2.7"⟩, ⟨"29.518", "6.5.6.2.8"⟩, ⟨"29.518", "6.5.6.2.10"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf broadcastObjects && !(neededIn broadcastObjects x).isEmpty
  demands x := (neededIn broadcastObjects x).all fun r => x.value.has r.name
  respected := { type := "OperationEvent", value := readJson "{\"opEventType\":\"AMF_CHANGE\",\"amfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"}" }
  broken := { type := "OperationEvent", value := readJson "{\"opEventType\":\"AMF_CHANGE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfBroadcastSessionsAreGiven.watch : Watch neededAttributesOfBroadcastSessionsAreGiven where read := broadcastValues "needed attributes of broadcast sessions are given"

/-- In the types for broadcast MBS sessions, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `broadcastObjects`). -/
abbrev attributesOfBroadcastSessionsStayInTheirCase : Rule (CommonValue "attributes of broadcast sessions stay in their case") where
  sources := [⟨"29.518", "6.5.6.2.5"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf broadcastObjects && !(shutOutIn broadcastObjects x).isEmpty
  demands x := (shutOutIn broadcastObjects x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "ContextUpdateReqData", value := readJson "{}", told := [(locationDependent, true)] }
  broken := { type := "ContextUpdateReqData", value := readJson "{\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]}}", told := [(locationDependent, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfBroadcastSessionsStayInTheirCase.watch : Watch attributesOfBroadcastSessionsStayInTheirCase where read := broadcastValues "attributes of broadcast sessions stay in their case"

/-- In the types for broadcast MBS sessions, an attribute with a case of its own may be given in this case (`offered` in `broadcastObjects`). -/
abbrev attributesOfBroadcastSessionsMayBeGivenInTheirCase : Rule (CommonValue "attributes of broadcast sessions may be given in their case") where
  sources := [⟨"29.518", "6.5.6.2.5"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf broadcastObjects && !(offeredIn broadcastObjects x).isEmpty
  demands x := (offeredIn broadcastObjects x).any fun r => x.value.has r.name
  respected := { type := "ContextUpdateReqData", value := readJson "{\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]}}", told := [(locationDependent, false)] }
  broken := { type := "ContextUpdateReqData", value := readJson "{}", told := [(locationDependent, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfBroadcastSessionsMayBeGivenInTheirCase.watch : Watch attributesOfBroadcastSessionsMayBeGivenInTheirCase where read := broadcastValues "attributes of broadcast sessions may be given in their case"

/-- In the types for broadcast MBS sessions, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfBroadcastSessionsMayBeGiven : Rule (CommonValue "optional attributes of broadcast sessions may be given") where
  sources := [⟨"29.518", "6.5.6.2.2"⟩, ⟨"29.518", "6.5.6.2.3"⟩, ⟨"29.518", "6.5.6.2.4"⟩, ⟨"29.518", "6.5.6.2.5"⟩, ⟨"29.518", "6.5.6.2.6"⟩, ⟨"29.518", "6.5.6.2.7"⟩, ⟨"29.518", "6.5.6.2.10"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf broadcastObjects && !(openIn broadcastObjects x).isEmpty
  demands x := (openIn broadcastObjects x).any fun r => x.value.has r.name
  respected := { type := "ContextCreateReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"notifyUri\":\"https://mbsmf1.example.com/n\",\"snssai\":{\"sst\":1},\"maxResponseTime\":30}" }
  broken := { type := "ContextCreateReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"notifyUri\":\"https://mbsmf1.example.com/n\",\"snssai\":{\"sst\":1}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfBroadcastSessionsMayBeGiven.watch : Watch optionalAttributesOfBroadcastSessionsMayBeGiven where read := broadcastValues "optional attributes of broadcast sessions may be given"

/-- In the types for broadcast MBS sessions, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `broadcastObjects`). -/
abbrev attributesOfBroadcastSessionsSayWhatIsKnown : Rule (CommonValue "attributes of broadcast sessions say what is known") where
  sources := [⟨"29.518", "6.5.6.2.2"⟩, ⟨"29.518", "6.5.6.2.3"⟩, ⟨"29.518", "6.5.6.2.4"⟩, ⟨"29.518", "6.5.6.2.5"⟩, ⟨"29.518", "6.5.6.2.6"⟩, ⟨"29.518", "6.5.6.2.7"⟩, ⟨"29.518", "6.5.6.2.8"⟩,
    ⟨"29.518", "6.5.6.2.9"⟩, ⟨"29.518", "6.5.6.2.10"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf broadcastObjects && !(knownIn broadcastObjects x).isEmpty
  demands x := (knownIn broadcastObjects x).all (givesWhatIsKnown x)
  respected := { type := "ContextCreateReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"notifyUri\":\"https://mbsmf1.example.com/n\",\"snssai\":{\"sst\":1},\"maxResponseTime\":30}", known := [("the longest time until the consumer hears of the completion", "30")] }
  broken := { type := "ContextCreateReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"notifyUri\":\"https://mbsmf1.example.com/n\",\"snssai\":{\"sst\":1},\"maxResponseTime\":60}", known := [("the longest time until the consumer hears of the completion", "30")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfBroadcastSessionsSayWhatIsKnown.watch : Watch attributesOfBroadcastSessionsSayWhatIsKnown where read := broadcastValues "attributes of broadcast sessions say what is known"

/-- In the types for broadcast MBS sessions, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, never two together, or one for a value of another (`bonds` in `broadcastObjects`). -/
abbrev attributesOfBroadcastSessionsKeepTheirBonds : Rule (CommonValue "attributes of broadcast sessions keep their bonds") where
  sources := [⟨"29.518", "6.5.6.2.2"⟩, ⟨"29.518", "6.5.6.2.5"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(bondsFor (bondsOfTypes broadcastObjects) x).isEmpty
  demands x := (bondsFor (bondsOfTypes broadcastObjects) x).all (bondHolds x)
  respected := { type := "ContextUpdateReqData", value := readJson "{\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]}}" }
  broken := { type := "ContextUpdateReqData", value := readJson "{\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]},\"mbsServiceAreaInfoList\":[{\"areaSessionId\":1,\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]}}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfBroadcastSessionsKeepTheirBonds.watch : Watch attributesOfBroadcastSessionsKeepTheirBonds where read := broadcastValues "attributes of broadcast sessions keep their bonds"

/-- The `ngranId` of a failure of an NG-RAN node has the identity of a gNB, `gNbId`. -/
abbrev failedNodeIsAGnb : Rule (CommonValue "failed node is a gnb") where
  sources := [⟨"29.518", "6.5.6.2.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "NgranFailureEvent" && x.value.has "ngranId"
  demands x := hasAlong ["ngranId", "gNbId"] x.value
  respected := { type := "NgranFailureEvent", value := readJson "{\"ngranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}},\"ngranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}" }
  broken := { type := "NgranFailureEvent", value := readJson "{\"ngranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"ngeNbId\":\"SMacroNGeNB-34B89\"},\"ngranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedNodeIsAGnb.watch : Watch failedNodeIsAGnb where read := broadcastValues "failed node is a gnb"

/-- The sender who wants to say something with a value of an enumeration on broadcast MBS sessions writes the value that means it (`meaningsIn broadcastEnumerations`). -/
abbrev valuesOfBroadcastSessionsAreWrittenWithTheirMeaning : Rule (CommonValue "values of broadcast sessions are written with their meaning") where
  sources := [⟨"29.518", "6.5.6.3.3"⟩, ⟨"29.518", "6.5.6.3.4"⟩, ⟨"29.518", "6.5.6.3.5"⟩, ⟨"29.518", "6.5.6.3.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (meaningsIn broadcastEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn broadcastEnumerations) x
  respected := { type := "OpEventType", value := readJson "\"AMF_CHANGE\"", known := [("meaning", "the AMF took over the session")] }
  broken := { type := "OpEventType", value := readJson "\"NG_RAN_EVENT\"", known := [("meaning", "the AMF took over the session")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfBroadcastSessionsAreWrittenWithTheirMeaning.watch : Watch valuesOfBroadcastSessionsAreWrittenWithTheirMeaning where read := broadcastValues "values of broadcast sessions are written with their meaning"

/-- The receiver takes from a value of an enumeration on broadcast MBS sessions what the table says (`meaningsIn broadcastEnumerations`). -/
abbrev valuesOfBroadcastSessionsAreReadWithTheirMeaning : Rule (CommonConclusion "values of broadcast sessions are read with their meaning") where
  sources := [⟨"29.518", "6.5.6.3.3"⟩, ⟨"29.518", "6.5.6.3.4"⟩, ⟨"29.518", "6.5.6.3.5"⟩, ⟨"29.518", "6.5.6.3.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (meaningsIn broadcastEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn broadcastEnumerations) x).any fun m => x.result == m.says
  respected := { type := "NgranFailureIndication", value := readJson "\"NG_RAN_RESTART_OR_START\"", field := "", result := "the NG-RAN node started or restarted" }
  broken := { type := "NgranFailureIndication", value := readJson "\"NG_RAN_RESTART_OR_START\"", field := "", result := "the NG-RAN node failed without a restart" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfBroadcastSessionsAreReadWithTheirMeaning.watch : Watch valuesOfBroadcastSessionsAreReadWithTheirMeaning where read := commonConclusions "values of broadcast sessions are read with their meaning"

/-- A value of an enumeration on broadcast MBS sessions is one of those in its table (`broadcastEnumerations`). -/
abbrev valuesOfBroadcastSessionsAreInTheirTable : Rule (CommonValue "values of broadcast sessions are in their table") where
  sources := [⟨"29.518", "6.5.6.3.3"⟩, ⟨"29.518", "6.5.6.3.4"⟩, ⟨"29.518", "6.5.6.3.5"⟩, ⟨"29.518", "6.5.6.3.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := broadcastEnumerations.any fun e => e.name == x.type
  demands x := broadcastBook.fitsType x.type x.value
  respected := { type := "NgapIeType", value := readJson "\"BC_TRA_REQ\"" }
  broken := { type := "NgapIeType", value := readJson "\"PDU_RES_SETUP_REQ\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfBroadcastSessionsAreInTheirTable.watch : Watch valuesOfBroadcastSessionsAreInTheirTable where read := broadcastValues "values of broadcast sessions are in their table"

/-- The flag on the N2 information of an update.
From: 29.518 6.5.6.2.5 -/
def broadcastFlags : List AmfFlag := [⟨"ContextUpdateReqData", "n2MbsInfoChangeInd", "the content of the N2 information changed", "the content of the N2 information did not change", false⟩]

/-- The sender who wants to say something with the flag on the change of the N2 information writes the value that means it, or leaves the attribute out where this means it (`(flagMeanings broadcastFlags)`). -/
abbrev flagsOfBroadcastSessionsAreWrittenWithTheirMeaning : Rule (CommonValue "flags of broadcast sessions are written with their meaning") where
  sources := [⟨"29.518", "6.5.6.2.5"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (flagMeanings broadcastFlags) x).isEmpty
  demands x := saysWhatIsWanted (flagMeanings broadcastFlags) x
  respected := { type := "ContextUpdateReqData", value := readJson "{\"n2MbsInfoChangeInd\":true}", known := [("meaning of n2MbsInfoChangeInd", "the content of the N2 information changed")] }
  broken := { type := "ContextUpdateReqData", value := readJson "{\"n2MbsInfoChangeInd\":false}", known := [("meaning of n2MbsInfoChangeInd", "the content of the N2 information changed")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfBroadcastSessionsAreWrittenWithTheirMeaning.watch : Watch flagsOfBroadcastSessionsAreWrittenWithTheirMeaning where read := broadcastValues "flags of broadcast sessions are written with their meaning"

/-- The receiver takes from the flag on the change of the N2 information what the table says, from its absence too where the table gives it a meaning (`(flagMeanings broadcastFlags)`). -/
abbrev flagsOfBroadcastSessionsAreReadWithTheirMeaning : Rule (CommonConclusion "flags of broadcast sessions are read with their meaning") where
  sources := [⟨"29.518", "6.5.6.2.5"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (flagMeanings broadcastFlags) x).isEmpty
  demands x := (meaningsRead (flagMeanings broadcastFlags) x).any fun m => x.result == m.says
  respected := { type := "ContextUpdateReqData", value := readJson "{\"n2MbsInfoChangeInd\":false}", field := "n2MbsInfoChangeInd", result := "the content of the N2 information did not change" }
  broken := { type := "ContextUpdateReqData", value := readJson "{\"n2MbsInfoChangeInd\":false}", field := "n2MbsInfoChangeInd", result := "the content of the N2 information changed" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfBroadcastSessionsAreReadWithTheirMeaning.watch : Watch flagsOfBroadcastSessionsAreReadWithTheirMeaning where read := commonConclusions "flags of broadcast sessions are read with their meaning"

def startAsked : String := "the consumer asked to establish the context of the session"
def updateAsked : String := "the consumer asked to update the context of the session"
/-- The status of the start or the update of a session, and the flag for its release, in each case. -/
def broadcastCases : List CommonCase := [
  ⟨"ContextCreateRspData", "operationStatus", [allRanAnswered], ["MBS_SESSION_START_COMPLETE"]⟩, ⟨"ContextUpdateRspData", "operationStatus", [allRanAnswered], ["MBS_SESSION_UPDATE_COMPLETE"]⟩,
  ⟨"ContextStatusNotification", "operationStatus", [startAsked, allRanAnswered], ["MBS_SESSION_START_COMPLETE"]⟩, ⟨"ContextStatusNotification", "operationStatus", [updateAsked, allRanAnswered], ["MBS_SESSION_UPDATE_COMPLETE"]⟩,
  ⟨"ContextStatusNotification", "operationStatus", [startAsked, someRanSilent], ["MBS_SESSION_START_INCOMPLETE"]⟩, ⟨"ContextStatusNotification", "operationStatus", [updateAsked, someRanSilent], ["MBS_SESSION_UPDATE_INCOMPLETE"]⟩,
  ⟨"ContextStatusNotification", "releasedInd", ["the AMF released the context because all the NG-RAN nodes of the session asked for it"], ["true"]⟩]

/-- The status of a broadcast session says how its start or its update went (`broadcastCases`): complete when all the NG-RAN nodes answered, and in a notification incomplete when the response time of the request ran out before. A notification has `releasedInd` true when the AMF released the context because all the NG-RAN nodes asked for it. -/
abbrev broadcastStatusTellsTheOutcome : Rule (CommonValue "broadcast status tells the outcome") where
  sources := [⟨"29.518", "6.5.6.2.3"⟩, ⟨"29.518", "6.5.6.2.4"⟩, ⟨"29.518", "6.5.6.2.6"⟩, ⟨"29.518", "6.5.6.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(casesFor broadcastCases x).isEmpty
  demands x := (casesFor broadcastCases x).all fun c => x.value.has c.field && c.values.contains (x.text c.field)
  respected := { type := "ContextStatusNotification", value := readJson "{\"operationStatus\":\"MBS_SESSION_UPDATE_INCOMPLETE\"}", told := [(updateAsked, true), (someRanSilent, true)] }
  broken := { type := "ContextStatusNotification", value := readJson "{\"operationStatus\":\"MBS_SESSION_UPDATE_COMPLETE\"}", told := [(updateAsked, true), (someRanSilent, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastStatusTellsTheOutcome.watch : Watch broadcastStatusTellsTheOutcome where read := broadcastValues "broadcast status tells the outcome"

def broadcastSilences : List NamfSilence := ["ContextCreateRspData", "ContextStatusNotification", "ContextUpdateRspData"].map fun t =>
  ⟨t, "operationStatus", [], "some NG-RAN nodes have not answered, and the response time still runs or the request gave none"⟩

/-- When an answer or a notification on a broadcast session has no `operationStatus`, the receiver takes this from it: not all the NG-RAN nodes have answered, and either the greatest response time still runs, or the request gave none. -/
abbrev absentStatusMeansMissingAnswers : Rule (CommonConclusion "absent status means missing answers") where
  sources := [⟨"29.518", "6.5.6.2.3"⟩, ⟨"29.518", "6.5.6.2.4"⟩, ⟨"29.518", "6.5.6.2.6"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := !(silencesRead broadcastSilences x).isEmpty
  demands x := (silencesRead broadcastSilences x).any fun s => x.result == s.says
  respected := { type := "ContextCreateRspData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}}}", field := "operationStatus", result := "some NG-RAN nodes have not answered, and the response time still runs or the request gave none" }
  broken := { type := "ContextCreateRspData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}}}", field := "operationStatus", result := "all the NG-RAN nodes answered" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absentStatusMeansMissingAnswers.watch : Watch absentStatusMeansMissingAnswers where read := commonConclusions "absent status means missing answers"

/-- Which slice the MB-SMF gives.
From: 29.518 6.5.6.2.2 -/
def slicesByDefault : List CommonDuty := [
  ⟨"gives the default S-NSSAI of its configuration", [["the function is the MB-SMF", "neither the NEF nor the MBSF gave an S-NSSAI for the session"]]⟩]

/-- An MB-SMF that got no S-NSSAI from the NEF or the MBSF for a broadcast session gives the default one of its configuration in the request to create the context. -/
abbrev sessionWithoutSliceHasTheDefaultOne : Rule (AmfDeed "session without slice has the default one") where
  sources := [⟨"29.518", "6.5.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.nfType != "AMF" && x.isDue slicesByDefault
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the default S-NSSAI of its configuration", told := [("the function is the MB-SMF", true), ("neither the NEF nor the MBSF gave an S-NSSAI for the session", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the default S-NSSAI of its configuration", told := [("the function is the MB-SMF", true), ("neither the NEF nor the MBSF gave an S-NSSAI for the session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionWithoutSliceHasTheDefaultOne.watch : Watch sessionWithoutSliceHasTheDefaultOne where read := amfDeeds "session without slice has the default one"

/-- Where the AMF does not update a session.
From: 29.518 6.5.6.2.5 -/
def updatesElsewhere : List CommonDuty := [
  ⟨"updates the session in the NG-RAN node", [["the request to update the session has ranIdList", "the NG-RAN node is not in ranIdList"]]⟩]

/-- An AMF does not update a broadcast session in an NG-RAN node that is not in the `ranIdList` of the request, when the request has one. -/
abbrev updateStaysInItsNodes : Rule (AmfDeed "update stays in its nodes") where
  sources := [⟨"29.518", "6.5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue updatesElsewhere
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "updates the session in the NG-RAN node", told := [("the request to update the session has ranIdList", true), ("the NG-RAN node is not in ranIdList", true)], done := false }
  broken := { nfType := "AMF", deed := "updates the session in the NG-RAN node", told := [("the request to update the session has ranIdList", true), ("the NG-RAN node is not in ranIdList", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateStaysInItsNodes.watch : Watch updateStaysInItsNodes where read := amfDeeds "update stays in its nodes"

/-- Where the AMF updates a session.
From: 29.518 6.5.6.2.5 -/
def updatesInTheList : List CommonDuty := [
  ⟨"updates the session in the NG-RAN node", [["the request to update the session has ranIdList", "the NG-RAN node is in ranIdList"]]⟩]

/-- An AMF updates a broadcast session in the NG-RAN nodes of the `ranIdList` of the request. -/
abbrev updateReachesItsNodes : Rule (AmfDeed "update reaches its nodes") where
  sources := [⟨"29.518", "6.5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue updatesInTheList
  demands x := x.done
  respected := { nfType := "AMF", deed := "updates the session in the NG-RAN node", told := [("the request to update the session has ranIdList", true), ("the NG-RAN node is in ranIdList", true)], done := true }
  broken := { nfType := "AMF", deed := "updates the session in the NG-RAN node", told := [("the request to update the session has ranIdList", true), ("the NG-RAN node is in ranIdList", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateReachesItsNodes.watch : Watch updateReachesItsNodes where read := amfDeeds "update reaches its nodes"

/-- When the AMF may leave out the NGAP signalling.
From: 29.518 6.5.6.2.5 -/
def signallingLeftOut : List CommonDuty := [
  ⟨"sends no NGAP message for the update", [["noNgapSignallingInd of the request is true"]]⟩]

/-- An AMF may send no NGAP message to any NG-RAN node for an update with `noNgapSignallingInd` true. -/
abbrev ngapMayBeLeftOut : Rule (AmfDeed "ngap may be left out") where
  sources := [⟨"29.518", "6.5.6.2.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue signallingLeftOut
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends no NGAP message for the update", told := [("noNgapSignallingInd of the request is true", true)], done := true }
  broken := { nfType := "AMF", deed := "sends no NGAP message for the update", told := [("noNgapSignallingInd of the request is true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngapMayBeLeftOut.watch : Watch ngapMayBeLeftOut where read := amfDeeds "ngap may be left out"

/-- Where the AMF notifies the status of a context.
From: 29.518 6.5.6.2.2, 29.518 6.5.6.2.5 -/
def callbacksReplaced : List CommonDuty := [
  ⟨"notifies the change of the status on notifyUri of the creation", [["the status of the context changed", "the AMF notifies the change", "no update of the context gave a notifyUri"]]⟩,
  ⟨"notifies the change of the status on notifyUri of the update", [["the status of the context changed", "the AMF notifies the change", "the latest notifyUri is that of an update"]]⟩]

/-- An AMF notifies the changes of the status of the context on the `notifyUri` of the request that created it, and on that of an update once an update gives one. -/
abbrev newCallbackOfASessionIsUsed : Rule (AmfDeed "new callback of a session is used") where
  sources := [⟨"29.518", "6.5.6.2.2"⟩, ⟨"29.518", "6.5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue callbacksReplaced
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the change of the status on notifyUri of the creation", told := [("the status of the context changed", true), ("the AMF notifies the change", true), ("no update of the context gave a notifyUri", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the change of the status on notifyUri of the creation", told := [("the status of the context changed", true), ("the AMF notifies the change", true), ("no update of the context gave a notifyUri", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newCallbackOfASessionIsUsed.watch : Watch newCallbackOfASessionIsUsed where read := amfDeeds "new callback of a session is used"

end FiveG.Amf
