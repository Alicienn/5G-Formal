import FiveG.Amf.ExposureApi

/-! The data types of the service of the AMF for multicast MBS sessions: what their objects have, what their values mean, and how a notification of failures follows the request (29.518 6.6.6). The methods, the errors, the binary data, the features and the security are with those of the other services, in the files whose names start with `Exposure`. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead meaningsIn holdsIn rowsIn saysTrue gives has lists notSo feature PolicyMeaning)

/-- Every object of the types for multicast MBS sessions is as its table says (`multicastObjects`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfMulticastSessionsHaveTheirAttributes : Rule (CommonValue "objects of multicast sessions have their attributes") where
  sources := [⟨"29.518", "6.6.6.2.2"⟩, ⟨"29.518", "6.6.6.2.3"⟩, ⟨"29.518", "6.6.6.2.4"⟩, ⟨"29.518", "6.6.6.2.5"⟩, ⟨"29.518", "6.6.6.2.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf multicastObjects
  demands x := multicastBook.fitsType x.type x.value
  respected := { type := "MbsN2MessageTransferReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_ACT_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}" }
  broken := { type := "MbsN2MessageTransferReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfMulticastSessionsHaveTheirAttributes.watch : Watch objectsOfMulticastSessionsHaveTheirAttributes where read := multicastValues "objects of multicast sessions have their attributes"

/-- In the types for multicast MBS sessions, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `multicastObjects`). -/
abbrev neededAttributesOfMulticastSessionsAreGiven : Rule (CommonValue "needed attributes of multicast sessions are given") where
  sources := [⟨"29.518", "6.6.6.2.2"⟩, ⟨"29.518", "6.6.6.2.3"⟩, ⟨"29.518", "6.6.6.2.5"⟩, ⟨"29.518", "6.6.6.2.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf multicastObjects && !(neededIn multicastObjects x).isEmpty
  demands x := (neededIn multicastObjects x).all fun r => x.value.has r.name
  respected := { type := "RanFailure", value := readJson "{\"ranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}", told := [(n2NotDelivered, true)] }
  broken := { type := "RanFailure", value := readJson "{\"ranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}}}", told := [(n2NotDelivered, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfMulticastSessionsAreGiven.watch : Watch neededAttributesOfMulticastSessionsAreGiven where read := multicastValues "needed attributes of multicast sessions are given"

/-- In the types for multicast MBS sessions, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `multicastObjects`). -/
abbrev attributesOfMulticastSessionsStayInTheirCase : Rule (CommonValue "attributes of multicast sessions stay in their case") where
  sources := [⟨"29.518", "6.6.6.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf multicastObjects && !(shutOutIn multicastObjects x).isEmpty
  demands x := (shutOutIn multicastObjects x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "MbsN2MessageTransferReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_ACT_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}", told := [(locationDependent, false)] }
  broken := { type := "MbsN2MessageTransferReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_ACT_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"areaSessionId\":1}", told := [(locationDependent, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfMulticastSessionsStayInTheirCase.watch : Watch attributesOfMulticastSessionsStayInTheirCase where read := multicastValues "attributes of multicast sessions stay in their case"

/-- In the types for multicast MBS sessions, an attribute with a case of its own may be given in this case (`offered` in `multicastObjects`). -/
abbrev attributesOfMulticastSessionsMayBeGivenInTheirCase : Rule (CommonValue "attributes of multicast sessions may be given in their case") where
  sources := [⟨"29.518", "6.6.6.2.2"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf multicastObjects && !(offeredIn multicastObjects x).isEmpty
  demands x := (offeredIn multicastObjects x).any fun r => x.value.has r.name
  respected := { type := "MbsN2MessageTransferReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_ACT_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"areaSessionId\":1}", told := [(locationDependent, true)] }
  broken := { type := "MbsN2MessageTransferReqData", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_ACT_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}", told := [(locationDependent, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfMulticastSessionsMayBeGivenInTheirCase.watch : Watch attributesOfMulticastSessionsMayBeGivenInTheirCase where read := multicastValues "attributes of multicast sessions may be given in their case"

/-- In the types for multicast MBS sessions, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfMulticastSessionsMayBeGiven : Rule (CommonValue "optional attributes of multicast sessions may be given") where
  sources := [⟨"29.518", "6.6.6.2.2"⟩, ⟨"29.518", "6.6.6.2.3"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf multicastObjects && !(openIn multicastObjects x).isEmpty
  demands x := (openIn multicastObjects x).any fun r => x.value.has r.name
  respected := { type := "MbsN2MessageTransferRspData", value := readJson "{\"result\":\"N2_INFO_TRANSFER_INITIATED\",\"failureList\":[{\"ranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}]}" }
  broken := { type := "MbsN2MessageTransferRspData", value := readJson "{\"result\":\"N2_INFO_TRANSFER_INITIATED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfMulticastSessionsMayBeGiven.watch : Watch optionalAttributesOfMulticastSessionsMayBeGiven where read := multicastValues "optional attributes of multicast sessions may be given"

/-- In the types for multicast MBS sessions, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `multicastObjects`). -/
abbrev attributesOfMulticastSessionsSayWhatIsKnown : Rule (CommonValue "attributes of multicast sessions say what is known") where
  sources := [⟨"29.518", "6.6.6.2.2"⟩, ⟨"29.518", "6.6.6.2.3"⟩, ⟨"29.518", "6.6.6.2.4"⟩, ⟨"29.518", "6.6.6.2.5"⟩, ⟨"29.518", "6.6.6.2.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf multicastObjects && !(knownIn multicastObjects x).isEmpty
  demands x := (knownIn multicastObjects x).all (givesWhatIsKnown x)
  respected := { type := "MbsN2MessageTransferRspData", value := readJson "{\"result\":\"PARTIAL_N2_INFO_TRANSFER\"}", known := [("the result of the transfer at the AMF", "\"PARTIAL_N2_INFO_TRANSFER\"")] }
  broken := { type := "MbsN2MessageTransferRspData", value := readJson "{\"result\":\"N2_INFO_TRANSFER_INITIATED\"}", known := [("the result of the transfer at the AMF", "\"PARTIAL_N2_INFO_TRANSFER\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfMulticastSessionsSayWhatIsKnown.watch : Watch attributesOfMulticastSessionsSayWhatIsKnown where read := multicastValues "attributes of multicast sessions say what is known"

/-- In the types for multicast MBS sessions, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, never two together, or one for a value of another (`bonds` in `multicastObjects`). -/
abbrev attributesOfMulticastSessionsKeepTheirBonds : Rule (CommonValue "attributes of multicast sessions keep their bonds") where
  sources := [⟨"29.518", "6.6.6.2.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(bondsFor (bondsOfTypes multicastObjects) x).isEmpty
  demands x := (bondsFor (bondsOfTypes multicastObjects) x).all (bondHolds x)
  respected := { type := "RanFailure", value := readJson "{\"ranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}" }
  broken := { type := "RanFailure", value := readJson "{\"ranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\",\"ranFailureCause\":{\"group\":1,\"value\":2}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfMulticastSessionsKeepTheirBonds.watch : Watch attributesOfMulticastSessionsKeepTheirBonds where read := multicastValues "attributes of multicast sessions keep their bonds"

/-- The sender who wants to say something with a value of an enumeration on multicast MBS sessions, and with the result of a transfer of N2 information, which 6.1 defines, writes the value that means it (`meaningsIn multicastEnumerations`). -/
abbrev valuesOfMulticastSessionsAreWrittenWithTheirMeaning : Rule (CommonValue "values of multicast sessions are written with their meaning") where
  sources := [⟨"29.518", "6.6.6.3.3"⟩, ⟨"29.518", "6.6.6.3.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (meaningsIn multicastEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn multicastEnumerations) x
  respected := { type := "MbsNgapIeType", value := readJson "\"MBS_SES_UPD_REQ\"", known := [("meaning", "Multicast Session Update Request Transfer")] }
  broken := { type := "MbsNgapIeType", value := readJson "\"MBS_SES_ACT_REQ\"", known := [("meaning", "Multicast Session Update Request Transfer")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfMulticastSessionsAreWrittenWithTheirMeaning.watch : Watch valuesOfMulticastSessionsAreWrittenWithTheirMeaning where read := multicastValues "values of multicast sessions are written with their meaning"

/-- The receiver takes from a value of an enumeration on multicast MBS sessions, and with the result of a transfer of N2 information, which 6.1 defines, what the table says (`meaningsIn multicastEnumerations`). -/
abbrev valuesOfMulticastSessionsAreReadWithTheirMeaning : Rule (CommonConclusion "values of multicast sessions are read with their meaning") where
  sources := [⟨"29.518", "6.6.6.3.3"⟩, ⟨"29.518", "6.6.6.3.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (meaningsIn multicastEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn multicastEnumerations) x).any fun m => x.result == m.says
  respected := { type := "RanFailureIndication", value := readJson "\"NG_RAN_FAILURE_WITHOUT_RESTART\"", field := "", result := "the NG-RAN node failed without a restart" }
  broken := { type := "RanFailureIndication", value := readJson "\"NG_RAN_FAILURE_WITHOUT_RESTART\"", field := "", result := "the AMF cannot reach the NG-RAN node to send it the N2 message" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfMulticastSessionsAreReadWithTheirMeaning.watch : Watch valuesOfMulticastSessionsAreReadWithTheirMeaning where read := commonConclusions "values of multicast sessions are read with their meaning"

/-- A value of an enumeration on multicast MBS sessions, and with the result of a transfer of N2 information, which 6.1 defines, is one of those in its table (`multicastEnumerations`). -/
abbrev valuesOfMulticastSessionsAreInTheirTable : Rule (CommonValue "values of multicast sessions are in their table") where
  sources := [⟨"29.518", "6.6.6.3.3"⟩, ⟨"29.518", "6.6.6.3.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := multicastEnumerations.any fun e => e.name == x.type
  demands x := multicastBook.fitsType x.type x.value
  respected := { type := "MbsNgapIeType", value := readJson "\"MBS_SES_DEACT_REQ\"" }
  broken := { type := "MbsNgapIeType", value := readJson "\"MBS_SES_REQ\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfMulticastSessionsAreInTheirTable.watch : Watch valuesOfMulticastSessionsAreInTheirTable where read := multicastValues "values of multicast sessions are in their table"

/-- What a notification of failures takes from the request for the transfer. -/
def takenFromTheTransfer : List String := ["areaSessionId", "notifyCorrelationId"]

/-- A notification of failures has `areaSessionId` and `notifyCorrelationId` when the request for the transfer had them, the latter with the same value. -/
abbrev failureNotificationFollowsTheTransfer : Rule (AmfSent "failure notification follows the transfer") where
  sources := [⟨"29.518", "6.6.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.wants [.notifyMulticast] && x.byAmf && namfBefore x == some .transferMulticast && takenFromTheTransfer.any (bodyBefore x).has
  demands x := (takenFromTheTransfer.filter (bodyBefore x).has).all fun k => x.json.has k && (k != "notifyCorrelationId" || textIn x.json k == textIn (bodyBefore x) k)
  respected := { sent := namfAsk .notifyMulticast "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"failureList\":[{\"ranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}],\"notifyCorrelationId\":\"c7\"}", follows := some (namfTurn .transferMulticast "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_ACT_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"notifyCorrelationId\":\"c7\",\"notifyUri\":\"https://smf1.example.com/n\"}" 200 "{}") }
  broken := { sent := namfAsk .notifyMulticast "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"failureList\":[{\"ranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}],\"notifyCorrelationId\":\"c8\"}", follows := some (namfTurn .transferMulticast "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_ACT_REQ\",\"ngapData\":{\"contentId\":\"n2\"}},\"notifyCorrelationId\":\"c7\",\"notifyUri\":\"https://smf1.example.com/n\"}" 200 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureNotificationFollowsTheTransfer.watch : Watch failureNotificationFollowsTheTransfer where read := amfMessages "failure notification follows the transfer"

/-- To which nodes the N2 message goes, and where its failures are told.
From: 29.518 6.6.6.2.2 -/
def nodesOfTheMessage : List CommonDuty := [
  ⟨"sends the N2 message to the NG-RAN node", [["the request for the transfer has ranNodeIdList", "the NG-RAN node is in ranNodeIdList"], ["the request for the transfer has no ranNodeIdList", "the NG-RAN node serves the MBS session"]]⟩,
  ⟨"tells the failure on notifyUri of the request", [["the request for the transfer has notifyUri", "the N2 procedure failed at an NG-RAN node of ranNodeIdList", "the AMF tells the failure in a notification"]]⟩]

/-- An AMF sends the N2 message of a transfer to the NG-RAN nodes of `ranNodeIdList` when the request has this list, and to those that serve the session otherwise. It tells a failure of the procedure at a node of the list on the `notifyUri` of the request. -/
abbrev n2MessageGoesToItsNodes : Rule (AmfDeed "n2 message goes to its nodes") where
  sources := [⟨"29.518", "6.6.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue nodesOfTheMessage
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the N2 message to the NG-RAN node", told := [("the request for the transfer has ranNodeIdList", true), ("the NG-RAN node is in ranNodeIdList", true)], done := true }
  broken := { nfType := "AMF", deed := "sends the N2 message to the NG-RAN node", told := [("the request for the transfer has ranNodeIdList", true), ("the NG-RAN node is in ranNodeIdList", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n2MessageGoesToItsNodes.watch : Watch n2MessageGoesToItsNodes where read := amfDeeds "n2 message goes to its nodes"

/-- To which nodes the N2 message does not go.
From: 29.518 6.6.6.2.2 -/
def nodesLeftOut : List CommonDuty := [
  ⟨"sends the N2 message to the NG-RAN node", [["the request for the transfer has ranNodeIdList", "the NG-RAN node is not in ranNodeIdList"]]⟩]

/-- An AMF does not send the N2 message of a transfer to an NG-RAN node outside `ranNodeIdList`, when the request has this list. -/
abbrev n2MessageStaysInItsNodes : Rule (AmfDeed "n2 message stays in its nodes") where
  sources := [⟨"29.518", "6.6.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue nodesLeftOut
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends the N2 message to the NG-RAN node", told := [("the request for the transfer has ranNodeIdList", true), ("the NG-RAN node is not in ranNodeIdList", true)], done := false }
  broken := { nfType := "AMF", deed := "sends the N2 message to the NG-RAN node", told := [("the request for the transfer has ranNodeIdList", true), ("the NG-RAN node is not in ranNodeIdList", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n2MessageStaysInItsNodes.watch : Watch n2MessageStaysInItsNodes where read := amfDeeds "n2 message stays in its nodes"

end FiveG.Amf
