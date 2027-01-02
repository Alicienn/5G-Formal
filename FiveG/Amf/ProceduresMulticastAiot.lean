import FiveG.Amf.ProceduresServices

/-! How a network function sends N2 messages of a multicast session, and messages for the devices of the ambient Internet of Things, through the AMF to the NG-RAN, and what the AMF notifies (29.518 5.7 and 5.8). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## Multicast sessions -/

/-- The occasions. -/
def multicastMessagesHaveTheirOccasionsCases : List CommonDuty := [
  ⟨"invokes the multicast N2MessageTransfer", [["an N2 message of the multicast MBS session has to reach the NG-RAN nodes", "the multicast MBS session is activated"], ["an N2 message of the multicast MBS session has to reach the NG-RAN nodes", "the multicast MBS session is deactivated"], ["an N2 message of the multicast MBS session has to reach the NG-RAN nodes", "the multicast MBS session is updated"]]⟩]
/-- A network function such as an MB-SMF has the AMF send an N2 message of a multicast session to the NG-RAN nodes that serve it, with N2MessageTransfer, when the session is activated, deactivated or updated. -/
abbrev multicastMessagesHaveTheirOccasions : Rule (AmfDeed "multicast messages have their occasions") where
  sources := [⟨"29.518", "5.7.1"⟩, ⟨"29.518", "5.7.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue multicastMessagesHaveTheirOccasionsCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes the multicast N2MessageTransfer", told := [("an N2 message of the multicast MBS session has to reach the NG-RAN nodes", true), ("the multicast MBS session is activated", true)], done := true }
  broken := { nfType := "SMF", deed := "invokes the multicast N2MessageTransfer", told := [("an N2 message of the multicast MBS session has to reach the NG-RAN nodes", true), ("the multicast MBS session is activated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastMessagesHaveTheirOccasions.watch : Watch multicastMessagesHaveTheirOccasions where read := amfDeeds "multicast messages have their occasions"

/-- The operations of this rule. -/
def multicastRequestsHaveTheirMethodAndUriOperations : List String := ["Multicast N2MessageTransfer", "Multicast Notify"]
/-- A transfer for a multicast session is a POST on the custom operation `transfer` of the service; a notification of a failure is a POST on the URI that the consumer gave. -/
abbrev multicastRequestsHaveTheirMethodAndUri : Rule (AmfSent "multicast requests have their method and uri") where
  sources := [⟨"29.518", "5.7.2.2"⟩, ⟨"29.518", "5.7.2.3"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isRequest && x.byNf && x.intent.any multicastRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "Multicast N2MessageTransfer" "{\"mbsSessionId\":{\"x\":1},\"n2MbsSmInfo\":{\"x\":1}}", intent := some "Multicast N2MessageTransfer" }
  broken := { sent := { procedureAsk "Multicast Notify" with request := { (procedureAsk "Multicast Notify").request with method := "HEAD" } }, intent := some "Multicast Notify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastRequestsHaveTheirMethodAndUri.watch : Watch multicastRequestsHaveTheirMethodAndUri where read := amfMessages "multicast requests have their method and uri"

/-- What the request has. -/
def multicastTransferHasItsContentContents : List ProcedureContent := [
  ⟨"Multicast N2MessageTransfer", 0, [[]], [], [], ["mbsSessionId"], []⟩,
  ⟨"Multicast N2MessageTransfer", 0, [[]], [], [], ["n2MbsSmInfo"], []⟩]
/-- The request has the identity of the MBS session and the container for the NG-RAN (MbsN2MessageTransferReqData). -/
abbrev multicastTransferHasItsContent : Rule (AmfSent "multicast transfer has its content") where
  sources := [⟨"29.518", "5.7.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents multicastTransferHasItsContentContents).isEmpty
  demands x := (x.contents multicastTransferHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "Multicast N2MessageTransfer" "{\"mbsSessionId\":{\"x\":1},\"n2MbsSmInfo\":{\"x\":1}}" }
  broken := { sent := procedureAsk "Multicast N2MessageTransfer" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastTransferHasItsContent.watch : Watch multicastTransferHasItsContent where read := amfMessages "multicast transfer has its content"

/-- What it may have. -/
def multicastTransferMayHaveMoreContents : List ProcedureContent := [
  ⟨"Multicast N2MessageTransfer", 0, [["the MBS session is a location dependent multicast session"]], [], [], ["areaSessionId"], []⟩,
  ⟨"Multicast N2MessageTransfer", 0, [["it and the AMF support the RAN-ID-LIST feature"]], [], [], ["ranNodeIdList"], []⟩,
  ⟨"Multicast N2MessageTransfer", 0, [["it and the AMF support the RAN-ID-LIST feature"]], [], [], ["notifyUri"], []⟩,
  ⟨"Multicast N2MessageTransfer", 0, [["it and the AMF support the RAN-ID-LIST feature"]], [], [], ["notifyCorrelationId"], []⟩]
/-- The request may also have the area session identity, for a session that depends on the location; and, with the feature RAN-ID-LIST, the NG-RAN nodes to reach, the URI for the notification of a failure in one of them, and a correlation identity for these notifications. -/
abbrev multicastTransferMayHaveMore : Rule (AmfSent "multicast transfer may have more") where
  sources := [⟨"29.518", "5.7.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents multicastTransferMayHaveMoreContents).isEmpty
  demands x := (x.contents multicastTransferMayHaveMoreContents).any x.contains
  respected := { sent := procedureAsk "Multicast N2MessageTransfer" "{\"mbsSessionId\":{\"x\":1},\"n2MbsSmInfo\":{\"x\":1},\"areaSessionId\":{\"x\":1}}", told := [("the MBS session is a location dependent multicast session", true)] }
  broken := { sent := procedureAsk "Multicast N2MessageTransfer", told := [("the MBS session is a location dependent multicast session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastTransferMayHaveMore.watch : Watch multicastTransferMayHaveMore where read := amfMessages "multicast transfer may have more"

/-- What it lacks. -/
def nodeListNeedsItsFeatureContents : List ProcedureContent := [
  ⟨"Multicast N2MessageTransfer", 0, [["the MBS session is not a location dependent multicast session"]], [], [], ["areaSessionId"], []⟩,
  ⟨"Multicast N2MessageTransfer", 0, [["it or the AMF does not support the RAN-ID-LIST feature"]], [], [], ["ranNodeIdList"], []⟩,
  ⟨"Multicast N2MessageTransfer", 0, [["it or the AMF does not support the RAN-ID-LIST feature"]], [], [], ["notifyUri"], []⟩,
  ⟨"Multicast N2MessageTransfer", 0, [["it or the AMF does not support the RAN-ID-LIST feature"]], [], [], ["notifyCorrelationId"], []⟩]
/-- Without this feature on both sides, the request has none of these three; for a session that does not depend on the location it has no area session identity. -/
abbrev nodeListNeedsItsFeature : Rule (AmfSent "node list needs its feature") where
  sources := [⟨"29.518", "5.7.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents nodeListNeedsItsFeatureContents).isEmpty
  demands x := (x.contents nodeListNeedsItsFeatureContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "Multicast N2MessageTransfer" "{\"mbsSessionId\":{\"x\":1},\"n2MbsSmInfo\":{\"x\":1}}", told := [("the MBS session is not a location dependent multicast session", true)] }
  broken := { sent := procedureAsk "Multicast N2MessageTransfer" "{\"notifyCorrelationId\":{\"x\":1}}", told := [("it or the AMF does not support the RAN-ID-LIST feature", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodeListNeedsItsFeature.watch : Watch nodeListNeedsItsFeature where read := amfMessages "node list needs its feature"

/-- To which nodes it goes. -/
def multicastMessageGoesToItsNodesCases : List CommonDuty := [
  ⟨"distributes the N2 message to the NG-RAN nodes listed in the request", [["it accepted a multicast N2MessageTransfer request", "it supports the RAN-ID-LIST feature", "the request has ranNodeIdList"]]⟩,
  ⟨"distributes the N2 message to the NG-RAN nodes with established shared delivery that it stores", [["it accepted a multicast N2MessageTransfer request", "it supports the RAN-ID-LIST feature", "the request has no ranNodeIdList", "it stores NG-RAN nodes with established shared delivery"]]⟩]
/-- An AMF with the feature sends the message to the nodes that the request lists; without a list in the request, to the nodes that it knows to have shared delivery. -/
abbrev multicastMessageGoesToItsNodes : Rule (AmfDeed "multicast message goes to its nodes") where
  sources := [⟨"29.518", "5.7.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue multicastMessageGoesToItsNodesCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "distributes the N2 message to the NG-RAN nodes listed in the request", told := [("it accepted a multicast N2MessageTransfer request", true), ("it supports the RAN-ID-LIST feature", true), ("the request has ranNodeIdList", true)], done := true }
  broken := { nfType := "AMF", deed := "distributes the N2 message to the NG-RAN nodes with established shared delivery that it stores", told := [("it accepted a multicast N2MessageTransfer request", true), ("it supports the RAN-ID-LIST feature", true), ("the request has no ranNodeIdList", true), ("it stores NG-RAN nodes with established shared delivery", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastMessageGoesToItsNodes.watch : Watch multicastMessageGoesToItsNodes where read := amfDeeds "multicast message goes to its nodes"

/-- To which it does not go. -/
def multicastMessageGoesToNoOtherNodeCases : List CommonDuty := [
  ⟨"distributes the N2 message to this NG-RAN node", [["it accepted a multicast N2MessageTransfer request", "it supports the RAN-ID-LIST feature", "the request has ranNodeIdList", "the node is not in ranNodeIdList"]]⟩]
/-- When the request lists the nodes, an AMF with the feature does not send the message to another node. -/
abbrev multicastMessageGoesToNoOtherNode : Rule (AmfDeed "multicast message goes to no other node") where
  sources := [⟨"29.518", "5.7.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue multicastMessageGoesToNoOtherNodeCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "distributes the N2 message to this NG-RAN node", told := [("it accepted a multicast N2MessageTransfer request", true), ("it supports the RAN-ID-LIST feature", true), ("the request has ranNodeIdList", true), ("the node is not in ranNodeIdList", true)], done := false }
  broken := { nfType := "AMF", deed := "distributes the N2 message to this NG-RAN node", told := [("it accepted a multicast N2MessageTransfer request", true), ("it supports the RAN-ID-LIST feature", true), ("the request has ranNodeIdList", true), ("the node is not in ranNodeIdList", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastMessageGoesToNoOtherNode.watch : Watch multicastMessageGoesToNoOtherNode where read := amfDeeds "multicast message goes to no other node"

/-- The code of success. -/
def multicastSuccessHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"Multicast N2MessageTransfer", [[]], [], [200]⟩]
/-- A transfer that succeeds is answered 200. -/
abbrev multicastSuccessHasItsCode : Rule (AmfSent "multicast success has its code") where
  sources := [⟨"29.518", "5.7.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers multicastSuccessHasItsCodeCodes).isEmpty
  demands x := (x.answers multicastSuccessHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "Multicast N2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\"}" }
  broken := { sent := procedureAnswer "Multicast N2MessageTransfer" 204 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastSuccessHasItsCode.watch : Watch multicastSuccessHasItsCode where read := amfMessages "multicast success has its code"

/-- What it has. -/
def multicastAnswerHasItsResultContents : List ProcedureContent := [
  ⟨"Multicast N2MessageTransfer", 200, [[]], [], [], ["result"], []⟩]
/-- The answer 200 has the result of the transfer (MbsN2MessageTransferRspData). -/
abbrev multicastAnswerHasItsResult : Rule (AmfSent "multicast answer has its result") where
  sources := [⟨"29.518", "5.7.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents multicastAnswerHasItsResultContents).isEmpty
  demands x := (x.contents multicastAnswerHasItsResultContents).all x.contains
  respected := { sent := procedureAnswer "Multicast N2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\"}" }
  broken := { sent := procedureAnswer "Multicast N2MessageTransfer" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastAnswerHasItsResult.watch : Watch multicastAnswerHasItsResult where read := amfMessages "multicast answer has its result"

/-- When it should answer. -/
def multicastTransferShouldBeAnsweredEarlyCases : List CommonDuty := [
  ⟨"responds with success to N2MessageTransfer", [["it received the first successful response of an NG-RAN", "it has not responded yet"]]⟩]
/-- The AMF should answer with success as soon as the first NG-RAN node has answered with success. -/
abbrev multicastTransferShouldBeAnsweredEarly : Rule (AmfDeed "multicast transfer should be answered early") where
  sources := [⟨"29.518", "5.7.2.2"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue multicastTransferShouldBeAnsweredEarlyCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "responds with success to N2MessageTransfer", told := [("it received the first successful response of an NG-RAN", true), ("it has not responded yet", true)], done := true }
  broken := { nfType := "AMF", deed := "responds with success to N2MessageTransfer", told := [("it received the first successful response of an NG-RAN", true), ("it has not responded yet", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastTransferShouldBeAnsweredEarly.watch : Watch multicastTransferShouldBeAnsweredEarly where read := amfDeeds "multicast transfer should be answered early"

/-- What is reported. -/
def failedNodesAreReportedCases : List CommonDuty := [
  ⟨"reports the failure with the NG-RAN node in the 200 answer or in a Notify request", [["it accepted a multicast N2MessageTransfer request", "it supports the RAN-ID-LIST feature", "the request has ranNodeIdList and notifyUri", "the N2 procedure failed with an NG-RAN node of ranNodeIdList"]]⟩]
/-- When the request lists the nodes and has a URI for the notification, an AMF with the feature reports each failure with one of these nodes: in the answer 200, or later with Notify. -/
abbrev failedNodesAreReported : Rule (AmfDeed "failed nodes are reported") where
  sources := [⟨"29.518", "5.7.2.2"⟩, ⟨"29.518", "5.7.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue failedNodesAreReportedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the failure with the NG-RAN node in the 200 answer or in a Notify request", told := [("it accepted a multicast N2MessageTransfer request", true), ("it supports the RAN-ID-LIST feature", true), ("the request has ranNodeIdList and notifyUri", true), ("the N2 procedure failed with an NG-RAN node of ranNodeIdList", true)], done := true }
  broken := { nfType := "AMF", deed := "reports the failure with the NG-RAN node in the 200 answer or in a Notify request", told := [("it accepted a multicast N2MessageTransfer request", true), ("it supports the RAN-ID-LIST feature", true), ("the request has ranNodeIdList and notifyUri", true), ("the N2 procedure failed with an NG-RAN node of ranNodeIdList", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedNodesAreReported.watch : Watch failedNodesAreReported where read := amfDeeds "failed nodes are reported"

/-- Where they stand. -/
def failedNodesAreListedInTheAnswerContents : List ProcedureContent := [
  ⟨"Multicast N2MessageTransfer", 200, [["the AMF reports in this answer failures with NG-RAN nodes of the request"]], [], [], ["failureList", "*", "ranId"], []⟩]
/-- An answer 200 that reports such failures has them in `failureList`. -/
abbrev failedNodesAreListedInTheAnswer : Rule (AmfSent "failed nodes are listed in the answer") where
  sources := [⟨"29.518", "5.7.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents failedNodesAreListedInTheAnswerContents).isEmpty
  demands x := (x.contents failedNodesAreListedInTheAnswerContents).all x.contains
  respected := { sent := procedureAnswer "Multicast N2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\",\"failureList\":[{\"ranId\":{\"x\":1}}]}", told := [("the AMF reports in this answer failures with NG-RAN nodes of the request", true)] }
  broken := { sent := procedureAnswer "Multicast N2MessageTransfer" 200, told := [("the AMF reports in this answer failures with NG-RAN nodes of the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedNodesAreListedInTheAnswer.watch : Watch failedNodesAreListedInTheAnswer where read := amfMessages "failed nodes are listed in the answer"

/-- What it has. -/
def multicastNoticeHasItsContentContents : List ProcedureContent := [
  ⟨"Multicast Notify", 0, [[]], [], [], ["mbsSessionId"], []⟩,
  ⟨"Multicast Notify", 0, [[]], [], [], ["failureList", "*", "ranId"], []⟩,
  ⟨"Multicast Notify", 0, [["the MBS session is a location dependent multicast session"]], [], [], ["areaSessionId"], []⟩]
/-- The notification has the identity of the MBS session and the failures, each with the identity of its NG-RAN node; and the area session identity, for a session that depends on the location. -/
abbrev multicastNoticeHasItsContent : Rule (AmfSent "multicast notice has its content") where
  sources := [⟨"29.518", "5.7.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents multicastNoticeHasItsContentContents).isEmpty
  demands x := (x.contents multicastNoticeHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "Multicast Notify" "{\"mbsSessionId\":{\"x\":1},\"failureList\":[{\"ranId\":{\"x\":1},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}]}" }
  broken := { sent := procedureAsk "Multicast Notify", told := [("the MBS session is a location dependent multicast session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastNoticeHasItsContent.watch : Watch multicastNoticeHasItsContent where read := amfMessages "multicast notice has its content"

/-- Each failure in the notification has its node and its cause, as a cause of NGAP or as an indication that the node has failed or cannot be reached. -/
abbrev eachFailureHasItsCause : Rule (AmfSent "each failure has its cause") where
  sources := [⟨"29.518", "5.7.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isRequest && x.byAmf && x.procedureIn ["Multicast Notify"]
  demands x := (placesIn ["failureList", "*"] x.json).all fun e => e.has "ranId" && (e.has "ranFailureCause" || e.has "ranFailureIndication")
  respected := { sent := procedureAsk "Multicast Notify" "{\"mbsSessionId\":{},\"failureList\":[{\"ranId\":{},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}]}" }
  broken := { sent := procedureAsk "Multicast Notify" "{\"mbsSessionId\":{},\"failureList\":[{\"ranId\":{}}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachFailureHasItsCause.watch : Watch eachFailureHasItsCause where read := amfMessages "each failure has its cause"

/-- When it has one. -/
def multicastNoticeHasItsCorrelationContents : List ProcedureContent := [
  ⟨"Multicast Notify", 0, [["the consumer gave a notification correlation identity in the N2MessageTransfer request"]], [], [], ["notifyCorrelationId"], []⟩]
/-- The notification has the correlation identity that the request for the transfer gave. -/
abbrev multicastNoticeHasItsCorrelation : Rule (AmfSent "multicast notice has its correlation") where
  sources := [⟨"29.518", "5.7.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents multicastNoticeHasItsCorrelationContents).isEmpty
  demands x := (x.contents multicastNoticeHasItsCorrelationContents).all x.contains
  respected := { sent := procedureAsk "Multicast Notify" "{\"mbsSessionId\":{\"x\":1},\"failureList\":[{\"ranId\":{\"x\":1},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}],\"notifyCorrelationId\":{\"x\":1}}", told := [("the consumer gave a notification correlation identity in the N2MessageTransfer request", true)] }
  broken := { sent := procedureAsk "Multicast Notify", told := [("the consumer gave a notification correlation identity in the N2MessageTransfer request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastNoticeHasItsCorrelation.watch : Watch multicastNoticeHasItsCorrelation where read := amfMessages "multicast notice has its correlation"

/-- When it has none. -/
def unaskedCorrelationIsNotGivenContents : List ProcedureContent := [
  ⟨"Multicast Notify", 0, [["the consumer gave no notification correlation identity in the N2MessageTransfer request"]], [], [], ["notifyCorrelationId"], []⟩]
/-- It has none when the request gave none. -/
abbrev unaskedCorrelationIsNotGiven : Rule (AmfSent "unasked correlation is not given") where
  sources := [⟨"29.518", "5.7.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents unaskedCorrelationIsNotGivenContents).isEmpty
  demands x := (x.contents unaskedCorrelationIsNotGivenContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "Multicast Notify" "{\"mbsSessionId\":{\"x\":1},\"failureList\":[{\"ranId\":{\"x\":1},\"ranFailureIndication\":\"NG_RAN_NOT_REACHABLE\"}]}", told := [("the consumer gave no notification correlation identity in the N2MessageTransfer request", true)] }
  broken := { sent := procedureAsk "Multicast Notify" "{\"notifyCorrelationId\":{\"x\":1}}", told := [("the consumer gave no notification correlation identity in the N2MessageTransfer request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unaskedCorrelationIsNotGiven.watch : Watch unaskedCorrelationIsNotGiven where read := amfMessages "unasked correlation is not given"

/-- The code of success. -/
def multicastNoticeIsAcknowledgedCodes : List ProcedureAnswer := [
  ⟨"Multicast Notify", [[]], [], [204]⟩]
/-- The consumer that accepts the notification answers 204. -/
abbrev multicastNoticeIsAcknowledged : Rule (AmfSent "multicast notice is acknowledged") where
  sources := [⟨"29.518", "5.7.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isSuccess && !(x.answers multicastNoticeIsAcknowledgedCodes).isEmpty
  demands x := (x.answers multicastNoticeIsAcknowledgedCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "Multicast Notify" 204 }
  broken := { sent := procedureAnswer "Multicast Notify" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastNoticeIsAcknowledged.watch : Watch multicastNoticeIsAcknowledged where read := amfMessages "multicast notice is acknowledged"

/-- The operations of this rule. -/
def multicastAcknowledgementHasNoContentOperations : List String := ["Multicast Notify"]
/-- The answer 204 to the notification has no content. -/
abbrev multicastAcknowledgementHasNoContent : Rule (AmfSent "multicast acknowledgement has no content") where
  sources := [⟨"29.518", "5.7.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isSuccess && x.status != 200 && x.procedureIn multicastAcknowledgementHasNoContentOperations
  demands x := x.sent.body.isEmpty
  respected := { sent := procedureAnswer "Multicast Notify" 204 }
  broken := { sent := procedureAnswer "Multicast Notify" 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastAcknowledgementHasNoContent.watch : Watch multicastAcknowledgementHasNoContent where read := amfMessages "multicast acknowledgement has no content"

/-! ## The ambient Internet of Things -/

/-- The occasions. -/
def ambientMessagesHaveTheirOccasionsCases : List CommonDuty := [
  ⟨"invokes the AIoT MessageDelivery", [["it has an AIoT inventory request for the NG-RAN"], ["it has an AIoT command request for the NG-RAN"], ["it has an AIoT session release command for the NG-RAN"]]⟩]
/-- An AIOTF has the AMF send its messages to the NG-RAN, for the devices of the ambient Internet of Things, with MessageDelivery: a request for an inventory, a command, or the release of a session. -/
abbrev ambientMessagesHaveTheirOccasions : Rule (AmfDeed "ambient messages have their occasions") where
  sources := [⟨"29.518", "5.8.1"⟩, ⟨"29.518", "5.8.2.2"⟩]
  strength := .must
  actors := ["AIOTF"]
  applies x := x.isNf && ["AIOTF"].contains x.nfType && x.isDue ambientMessagesHaveTheirOccasionsCases
  demands x := x.done
  respected := { nfType := "AIOTF", deed := "invokes the AIoT MessageDelivery", told := [("it has an AIoT inventory request for the NG-RAN", true)], done := true }
  broken := { nfType := "AIOTF", deed := "invokes the AIoT MessageDelivery", told := [("it has an AIoT inventory request for the NG-RAN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambientMessagesHaveTheirOccasions.watch : Watch ambientMessagesHaveTheirOccasions where read := amfDeeds "ambient messages have their occasions"

/-- The operations of this rule. -/
def ambientRequestsHaveTheirMethodAndUriOperations : List String := ["AIoT MessageDelivery", "AIoT Notify"]
/-- A delivery is a POST on the custom operation `transfer` of the service; a notification is a POST on the URI that the AIOTF gave in its request. -/
abbrev ambientRequestsHaveTheirMethodAndUri : Rule (AmfSent "ambient requests have their method and uri") where
  sources := [⟨"29.518", "5.8.2.2"⟩, ⟨"29.518", "5.8.2.3"⟩]
  strength := .must
  actors := ["AIOTF", "AMF"]
  applies x := x.isRequest && x.byNf && x.intent.any ambientRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "AIoT MessageDelivery" "{\"aiotMessage\":{\"x\":1},\"aiotMessageType\":\"INVENTORY_REQUEST\",\"notifUri\":\"http://smf1.example.com/notify/7\"}", intent := some "AIoT MessageDelivery" }
  broken := { sent := { procedureAsk "AIoT Notify" with request := { (procedureAsk "AIoT Notify").request with method := "HEAD" } }, intent := some "AIoT Notify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambientRequestsHaveTheirMethodAndUri.watch : Watch ambientRequestsHaveTheirMethodAndUri where read := amfMessages "ambient requests have their method and uri"

/-- What it has. -/
def ambientDeliveryHasItsContentContents : List ProcedureContent := [
  ⟨"AIoT MessageDelivery", 0, [[]], [], [], ["aiotMessage"], []⟩,
  ⟨"AIoT MessageDelivery", 0, [[]], [], [], ["aiotMessageType"], ["INVENTORY_REQUEST", "COMMAND_REQUEST", "AIOT_SESSION_RELEASE_COMMAND"]⟩,
  ⟨"AIoT MessageDelivery", 0, [[]], [], [], ["notifUri"], []⟩]
/-- The request has the message for the NG-RAN (AiotMessageReq), of one of the kinds that the AIOTF sends: a request for an inventory, a command, or the release of a session. It gives the URI for the notifications. -/
abbrev ambientDeliveryHasItsContent : Rule (AmfSent "ambient delivery has its content") where
  sources := [⟨"29.518", "5.8.2.2"⟩, ⟨"29.518", "5.8.2.3"⟩]
  strength := .must
  actors := ["AIOTF"]
  applies x := x.byNf && !(x.contents ambientDeliveryHasItsContentContents).isEmpty
  demands x := (x.contents ambientDeliveryHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "AIoT MessageDelivery" "{\"aiotMessage\":{\"x\":1},\"aiotMessageType\":\"INVENTORY_REQUEST\",\"notifUri\":\"http://smf1.example.com/notify/7\"}" }
  broken := { sent := procedureAsk "AIoT MessageDelivery" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambientDeliveryHasItsContent.watch : Watch ambientDeliveryHasItsContent where read := amfMessages "ambient delivery has its content"

/-- What it does. -/
def ambientMessageIsForwardedCases : List CommonDuty := [
  ⟨"transfers the AIoT message to the NG-RAN", [["it accepted an AIoT MessageDelivery request"]]⟩]
/-- The AMF sends the message of an accepted request to the NG-RAN. -/
abbrev ambientMessageIsForwarded : Rule (AmfDeed "ambient message is forwarded") where
  sources := [⟨"29.518", "5.8.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue ambientMessageIsForwardedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "transfers the AIoT message to the NG-RAN", told := [("it accepted an AIoT MessageDelivery request", true)], done := true }
  broken := { nfType := "AMF", deed := "transfers the AIoT message to the NG-RAN", told := [("it accepted an AIoT MessageDelivery request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambientMessageIsForwarded.watch : Watch ambientMessageIsForwarded where read := amfDeeds "ambient message is forwarded"

/-- A delivery that succeeds is answered 204 without content, and so is a notification. -/
abbrev ambientSuccessIsAnEmpty204 : Rule (AmfSent "ambient success is an empty 204") where
  sources := [⟨"29.518", "5.8.2.2"⟩, ⟨"29.518", "5.8.2.3"⟩]
  strength := .must
  actors := ["AMF", "AIOTF"]
  applies x := x.isSuccess && x.procedureIn ["AIoT MessageDelivery", "AIoT Notify"]
  demands x := x.status == 204 && x.sent.body.isEmpty
  respected := { sent := procedureAnswer "AIoT MessageDelivery" 204 }
  broken := { sent := procedureAnswer "AIoT Notify" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambientSuccessIsAnEmpty204.watch : Watch ambientSuccessIsAnEmpty204 where read := amfMessages "ambient success is an empty 204"

/-- What is notified. -/
def ambientReportsAreNotifiedCases : List CommonDuty := [
  ⟨"notifies the AIOTF with the AIoT Notify", [["the AIOTF invoked the AIoT MessageDelivery", "it received an AIoT message from the NG-RAN for the AIOTF"]]⟩]
/-- The request for a delivery is also a subscription to what comes back. The AMF notifies the AIOTF of the messages that the NG-RAN sends about it. -/
abbrev ambientReportsAreNotified : Rule (AmfDeed "ambient reports are notified") where
  sources := [⟨"29.518", "5.8.1"⟩, ⟨"29.518", "5.8.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue ambientReportsAreNotifiedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the AIOTF with the AIoT Notify", told := [("the AIOTF invoked the AIoT MessageDelivery", true), ("it received an AIoT message from the NG-RAN for the AIOTF", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the AIOTF with the AIoT Notify", told := [("the AIOTF invoked the AIoT MessageDelivery", true), ("it received an AIoT message from the NG-RAN for the AIOTF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambientReportsAreNotified.watch : Watch ambientReportsAreNotified where read := amfDeeds "ambient reports are notified"

/-- What it has. -/
def ambientNoticeHasItsContentContents : List ProcedureContent := [
  ⟨"AIoT Notify", 0, [[]], [], [], ["aiotMessage"], []⟩,
  ⟨"AIoT Notify", 0, [[]], [], [], ["aiotMessageType"], []⟩]
/-- The notification has the kind of the message and what the NG-RAN sent (AiotInfoNotification). -/
abbrev ambientNoticeHasItsContent : Rule (AmfSent "ambient notice has its content") where
  sources := [⟨"29.518", "5.8.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents ambientNoticeHasItsContentContents).isEmpty
  demands x := (x.contents ambientNoticeHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "AIoT Notify" "{\"aiotMessage\":{\"x\":1},\"aiotMessageType\":\"INVENTORY_REPORT\"}" }
  broken := { sent := procedureAsk "AIoT Notify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambientNoticeHasItsContent.watch : Watch ambientNoticeHasItsContent where read := amfMessages "ambient notice has its content"

/-- When it ends. -/
def ambientSessionEndsWithItsLastMessageCases : List CommonDuty := [
  ⟨"removes the AIoT subscription context", [["it has sent a notification with AIOT_SESSION_RELEASE_COMPLETE"], ["it has sent a notification with INVENTORY_FAILURE"]]⟩]
/-- After it has notified that a session is released (`AIOT_SESSION_RELEASE_COMPLETE`) or that an inventory failed (`INVENTORY_FAILURE`), the AMF releases the session and removes the subscription. -/
abbrev ambientSessionEndsWithItsLastMessage : Rule (AmfDeed "ambient session ends with its last message") where
  sources := [⟨"29.518", "5.8.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue ambientSessionEndsWithItsLastMessageCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "removes the AIoT subscription context", told := [("it has sent a notification with AIOT_SESSION_RELEASE_COMPLETE", true)], done := true }
  broken := { nfType := "AMF", deed := "removes the AIoT subscription context", told := [("it has sent a notification with AIOT_SESSION_RELEASE_COMPLETE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambientSessionEndsWithItsLastMessage.watch : Watch ambientSessionEndsWithItsLastMessage where read := amfDeeds "ambient session ends with its last message"

/-- When it does not end. -/
def ambientSessionOutlivesItsMessagesCases : List CommonDuty := [
  ⟨"removes the AIoT subscription context because of a message of the NG-RAN", [["it has not sent the notification of this message yet"]]⟩]
/-- The AMF does not remove the subscription before it has sent such a notification. -/
abbrev ambientSessionOutlivesItsMessages : Rule (AmfDeed "ambient session outlives its messages") where
  sources := [⟨"29.518", "5.8.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue ambientSessionOutlivesItsMessagesCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "removes the AIoT subscription context because of a message of the NG-RAN", told := [("it has not sent the notification of this message yet", true)], done := false }
  broken := { nfType := "AMF", deed := "removes the AIoT subscription context because of a message of the NG-RAN", told := [("it has not sent the notification of this message yet", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambientSessionOutlivesItsMessages.watch : Watch ambientSessionOutlivesItsMessages where read := amfDeeds "ambient session outlives its messages"

/-! ## Failures of both services -/

/-- The codes and the application errors, from the tables of 6.6 and 6.7. -/
def deliveryFailures : List ProcedureFailure := [
  ⟨"Multicast N2MessageTransfer", [(307, []), (308, []), (404, ["MBS_SESSION_NOT_FOUND"])], ""⟩,
  ⟨"AIoT MessageDelivery", [(307, []), (308, []), (504, ["TARGET_NF_NOT_REACHABLE"])], ""⟩]
/-- A transfer for a multicast session, or a delivery for the ambient Internet of Things, that fails or is redirected is answered with a code that the table of its operation lists (`deliveryFailures`), or with an error code that 29.500 makes mandatory for a POST. -/
abbrev failedDeliveryHasAListedCode : Rule (AmfSent "failed delivery has alisted code") where
  sources := [⟨"29.518", "5.7.2.2"⟩, ⟨"29.518", "5.8.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures deliveryFailures).isEmpty
  demands x := (x.failures deliveryFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "Multicast N2MessageTransfer" 404 "{\"cause\":\"MBS_SESSION_NOT_FOUND\"}" }
  broken := { sent := procedureAnswer "AIoT MessageDelivery" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDeliveryHasAListedCode.watch : Watch failedDeliveryHasAListedCode where read := amfMessages "failed delivery has alisted code"

/-- A notification of one of these services that fails or is redirected is answered 307 or 308, as its table has no other, or with an error code that 29.500 makes mandatory for a POST. -/
abbrev refusedDeliveryNoticeHasAListedCode : Rule (AmfSent "refused delivery notice has alisted code") where
  sources := [⟨"29.518", "5.7.2.3"⟩, ⟨"29.518", "5.8.2.3"⟩]
  strength := .must
  actors := ["NF service consumer", "AIOTF"]
  applies x := x.byNf && x.isFailure && x.procedureIn ["Multicast Notify", "AIoT Notify"]
  demands x := x.failsAsListed ⟨"", [(307, []), (308, [])], ""⟩
  respected := { sent := procedureAnswer "Multicast Notify" 403 "{\"cause\":\"MODIFICATION_NOT_ALLOWED\"}" }
  broken := { sent := procedureAnswer "AIoT Notify" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedDeliveryNoticeHasAListedCode.watch : Watch refusedDeliveryNoticeHasAListedCode where read := amfMessages "refused delivery notice has alisted code"

/-- An answer 4xx or 5xx to one of these requests, or to the notification for a multicast session, may have problem details with a cause. -/
abbrev failedDeliveryMayBeExplained : Rule (AmfSent "failed delivery may be explained") where
  sources := [⟨"29.518", "5.7.2.2"⟩, ⟨"29.518", "5.7.2.3"⟩, ⟨"29.518", "5.8.2.2"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && 400 ≤ x.status && x.procedureIn ["Multicast N2MessageTransfer", "Multicast Notify", "AIoT MessageDelivery"]
  demands x := x.shows (["cause"], "")
  respected := { sent := procedureAnswer "Multicast N2MessageTransfer" 404 "{\"cause\":\"MBS_SESSION_NOT_FOUND\"}" }
  broken := { sent := procedureAnswer "Multicast N2MessageTransfer" 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDeliveryMayBeExplained.watch : Watch failedDeliveryMayBeExplained where read := amfMessages "failed delivery may be explained"

/-- An answer that refuses the notification for the ambient Internet of Things has problem details with a cause. -/
abbrev refusedAmbientNoticeIsExplained : Rule (AmfSent "refused ambient notice is explained") where
  sources := [⟨"29.518", "5.8.2.3"⟩]
  strength := .must
  actors := ["AIOTF"]
  applies x := x.byNf && 400 ≤ x.status && x.procedureIn ["AIoT Notify"]
  demands x := x.shows (["cause"], "")
  respected := { sent := procedureAnswer "AIoT Notify" 403 "{\"cause\":\"MODIFICATION_NOT_ALLOWED\"}" }
  broken := { sent := procedureAnswer "AIoT Notify" 403 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedAmbientNoticeIsExplained.watch : Watch refusedAmbientNoticeIsExplained where read := amfMessages "refused ambient notice is explained"

end FiveG.Amf
