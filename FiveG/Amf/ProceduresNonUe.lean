import FiveG.Amf.ProceduresServices

/-! How network functions send N2 information that belongs to no UE through the AMF, subscribe to it, and are notified of it: positioning, warnings, configuration of the RAN and timing (29.518 5.2.2.4). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## The transfer -/

/-- The occasions of the transfer. -/
def nonUeTransferHasItsOccasionsCases : List CommonDuty := [
  ⟨"invokes NonUeN2MessageTransfer", [["an LMF obtains network assistance data that belongs to no UE"], ["it gives positioning information to the NG-RAN for the collection of data"], ["a CBCF or a PWS-IWF has a warning message for the NG-RAN"], ["a source AMF received RAN configuration information for the target NG-RAN"], ["a source AMF received RIM information for the target NG-RAN"], ["an LMF has assistance data to be broadcast"], ["a TSCTSF has control information for the reports on the clock quality"]]⟩]
/-- A network function sends N2 information that belongs to no UE with NonUeN2MessageTransfer in its procedures: an LMF, NRPPa information to obtain assistance data, to give positioning information for the collection of data, and to broadcast assistance data; a CBCF or a PWS-IWF, warning messages; a source AMF, the configuration information and the RIM information that the source NG-RAN has for the target NG-RAN; a TSCTSF, the control of the reports on the clock quality. -/
abbrev nonUeTransferHasItsOccasions : Rule (AmfDeed "non ue transfer has its occasions") where
  sources := [⟨"29.518", "5.2.2.4.1.1"⟩, ⟨"29.518", "5.2.2.4.1.2"⟩, ⟨"29.518", "5.2.2.4.1.3"⟩, ⟨"29.518", "5.2.2.4.1.4"⟩, ⟨"29.518", "5.2.2.4.1.5"⟩, ⟨"29.518", "5.2.2.4.1.6"⟩, ⟨"29.518", "5.2.2.4.1.7"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue nonUeTransferHasItsOccasionsCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes NonUeN2MessageTransfer", told := [("an LMF obtains network assistance data that belongs to no UE", true)], done := true }
  broken := { nfType := "SMF", deed := "invokes NonUeN2MessageTransfer", told := [("an LMF obtains network assistance data that belongs to no UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeTransferHasItsOccasions.watch : Watch nonUeTransferHasItsOccasions where read := amfDeeds "non ue transfer has its occasions"

/-- The operations of this rule. -/
def nonUeRequestsHaveTheirMethodAndUriOperations : List String := ["NonUeN2MessageTransfer", "NonUeN2InfoSubscribe", "NonUeN2InfoUnSubscribe", "NonUeN2InfoNotify"]
/-- A request on N2 information that belongs to no UE has the method and the URI of its operation (`commRows`): a POST on `transfer` of the collection of these messages; a POST on the collection of subscriptions, and a DELETE on one of them; a notification is a POST on the URI that the consumer gave in its subscription. -/
abbrev nonUeRequestsHaveTheirMethodAndUri : Rule (AmfSent "non ue requests have their method and uri") where
  sources := [⟨"29.518", "5.2.2.4.1.1"⟩, ⟨"29.518", "5.2.2.4.2.1"⟩, ⟨"29.518", "5.2.2.4.3.1"⟩, ⟨"29.518", "5.2.2.4.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isRequest && x.byNf && x.intent.any nonUeRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "NonUeN2MessageTransfer" "{\"n2Information\":{\"n2InformationClass\":\"NRPPa\",\"nrppaInfo\":{\"nfId\":{\"x\":1},\"nrppaPdu\":{\"x\":1}}},\"globalRanNodeList\":{\"x\":1}}", intent := some "NonUeN2MessageTransfer" }
  broken := { sent := { procedureAsk "NonUeN2InfoNotify" with request := { (procedureAsk "NonUeN2InfoNotify").request with method := "HEAD" } }, intent := some "NonUeN2InfoNotify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeRequestsHaveTheirMethodAndUri.watch : Watch nonUeRequestsHaveTheirMethodAndUri where read := amfMessages "non ue requests have their method and uri"

/-- What each request has. -/
def nonUeTransferHasItsInformationContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 0, [[]], [], [], ["n2Information"], []⟩]
/-- Each request has the N2 information to transfer. -/
abbrev nonUeTransferHasItsInformation : Rule (AmfSent "non ue transfer has its information") where
  sources := [⟨"29.518", "5.2.2.4.1.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents nonUeTransferHasItsInformationContents).isEmpty
  demands x := (x.contents nonUeTransferHasItsInformationContents).all x.contains
  respected := { sent := procedureAsk "NonUeN2MessageTransfer" "{\"n2Information\":{\"n2InformationClass\":\"NRPPa\",\"nrppaInfo\":{\"nfId\":{\"x\":1},\"nrppaPdu\":{\"x\":1}}},\"globalRanNodeList\":{\"x\":1}}" }
  broken := { sent := procedureAsk "NonUeN2MessageTransfer" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeTransferHasItsInformation.watch : Watch nonUeTransferHasItsInformation where read := amfMessages "non ue transfer has its information"

/-- What each procedure adds. -/
def nonUeTransferFitsItsProcedureContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 0, [["the request obtains network assistance data, or gives positioning information to the NG-RAN"], ["the request broadcasts assistance data"]], [], [], ["n2Information", "n2InformationClass"], ["NRPPa"]⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request obtains network assistance data, or gives positioning information to the NG-RAN"], ["the request broadcasts assistance data"]], [], [], ["n2Information", "nrppaInfo", "nrppaPdu"], []⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request obtains network assistance data, or gives positioning information to the NG-RAN"], ["the request broadcasts assistance data"]], [], [], ["n2Information", "nrppaInfo", "nfId"], []⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request obtains network assistance data, or gives positioning information to the NG-RAN"], ["the request broadcasts assistance data"]], [], [], ["globalRanNodeList"], []⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request transfers a warning message"]], [], [], ["n2Information", "n2InformationClass"], ["PWS"]⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request transfers a warning message"]], [], [], ["n2Information", "pwsInfo", "pwsContainer"], []⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request transfers RAN configuration information"], ["the request transfers RIM information"]], [], [], ["n2Information", "n2InformationClass"], ["RAN"]⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request transfers RAN configuration information"], ["the request transfers RIM information"]], [], [], ["n2Information", "ranInfo", "n2InfoContent"], []⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request transfers RAN configuration information"], ["the request transfers RIM information"]], [], [], ["globalRanNodeList"], []⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request transfers a timing synchronization status request"]], [], [], ["n2Information", "n2InformationClass"], ["TSS"]⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request transfers a timing synchronization status request"]], [], [], ["n2Information", "tssInfo", "tssContainer"], []⟩,
  ⟨"NonUeN2MessageTransfer", 0, [["the request transfers a timing synchronization status request"]], [], [], ["n2Information", "tssInfo", "nfId"], []⟩]
/-- What the request has in each procedure. For assistance data, an NRPPa PDU of the class NRPPa, the RAN nodes to reach, and the instance identity of the consumer. For a warning, the message of the class PWS. For the configuration of the RAN and for RIM, the information element that the source NG-RAN sent, of the class RAN, and the RAN node that it is for. For timing, the NGAP request of the class TSS and the instance identity of the consumer. -/
abbrev nonUeTransferFitsItsProcedure : Rule (AmfSent "non ue transfer fits its procedure") where
  sources := [⟨"29.518", "5.2.2.4.1.2"⟩, ⟨"29.518", "5.2.2.4.1.3"⟩, ⟨"29.518", "5.2.2.4.1.4"⟩, ⟨"29.518", "5.2.2.4.1.5"⟩, ⟨"29.518", "5.2.2.4.1.6"⟩, ⟨"29.518", "5.2.2.4.1.7"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents nonUeTransferFitsItsProcedureContents).isEmpty
  demands x := (x.contents nonUeTransferFitsItsProcedureContents).all x.contains
  respected := { sent := procedureAsk "NonUeN2MessageTransfer" "{\"n2Information\":{\"n2InformationClass\":\"NRPPa\",\"nrppaInfo\":{\"nfId\":{\"x\":1},\"nrppaPdu\":{\"x\":1}}},\"globalRanNodeList\":{\"x\":1}}", told := [("the request obtains network assistance data, or gives positioning information to the NG-RAN", true)] }
  broken := { sent := procedureAsk "NonUeN2MessageTransfer", told := [("the request transfers a timing synchronization status request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeTransferFitsItsProcedure.watch : Watch nonUeTransferFitsItsProcedure where read := amfMessages "non ue transfer fits its procedure"

/-- A warning goes to the RAN nodes that the request lists, to the tracking areas that it lists with the RAT to take, or to all the nodes of a RAT. A timing request names RAN nodes or tracking areas. -/
abbrev warningAndTimingNameTheirNodes : Rule (AmfSent "warning and timing name their nodes") where
  sources := [⟨"29.518", "5.2.2.4.1.3"⟩, ⟨"29.518", "5.2.2.4.1.7"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.invokes ["NonUeN2MessageTransfer"] && (x.shows (["n2Information", "n2InformationClass"], "PWS") || x.shows (["n2Information", "n2InformationClass"], "TSS"))
  demands x := x.shows (["globalRanNodeList"], "") || if x.shows (["n2Information", "n2InformationClass"], "PWS") then x.shows (["ratSelector"], "") else x.shows (["taiList"], "")
  respected := { sent := procedureAsk "NonUeN2MessageTransfer" "{\"ratSelector\":\"NR\",\"n2Information\":{\"n2InformationClass\":\"PWS\",\"pwsInfo\":{}}}" }
  broken := { sent := procedureAsk "NonUeN2MessageTransfer" "{\"taiList\":[{}],\"n2Information\":{\"n2InformationClass\":\"PWS\",\"pwsInfo\":{}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningAndTimingNameTheirNodes.watch : Watch warningAndTimingNameTheirNodes where read := amfMessages "warning and timing name their nodes"

/-- What a warning may add. -/
def warningMayAskForMoreContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 0, [[]], [(["n2Information", "n2InformationClass"], "PWS")], [], ["n2Information", "pwsInfo", "omcId"], []⟩,
  ⟨"NonUeN2MessageTransfer", 0, [[]], [(["n2Information", "n2InformationClass"], "PWS")], [], ["n2Information", "pwsInfo", "sendRanResponse"], []⟩]
/-- A request with a warning may also have the identity of the OMC and the indication that the answers of the RAN are wanted. -/
abbrev warningMayAskForMore : Rule (AmfSent "warning may ask for more") where
  sources := [⟨"29.518", "5.2.2.4.1.3"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents warningMayAskForMoreContents).isEmpty
  demands x := (x.contents warningMayAskForMoreContents).any x.contains
  respected := { sent := procedureAsk "NonUeN2MessageTransfer" "{\"n2Information\":{\"n2InformationClass\":\"PWS\",\"nrppaInfo\":{\"nfId\":{\"x\":1},\"nrppaPdu\":{\"x\":1}},\"pwsInfo\":{\"omcId\":{\"x\":1},\"sendRanResponse\":{\"x\":1}}},\"globalRanNodeList\":{\"x\":1}}" }
  broken := { sent := procedureAsk "NonUeN2MessageTransfer" "{\"n2Information\":{\"n2InformationClass\":\"PWS\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningMayAskForMore.watch : Watch warningMayAskForMore where read := amfMessages "warning may ask for more"

/-! ## What the AMF does with it -/

/-- To which nodes. -/
def warningGoesToItsNodesCases : List CommonDuty := [
  ⟨"forwards the message to the nodes in globalRanNodeList", [["it accepts a request that transfers a warning message", "the request has globalRanNodeList"]]⟩,
  ⟨"forwards the message to the nodes of the RAT in ratSelector that serve the tracking areas in taiList", [["it accepts a request that transfers a warning message", "the request has no globalRanNodeList", "the request has taiList"]]⟩,
  ⟨"forwards the message to all attached nodes of the RAT in ratSelector", [["it accepts a request that transfers a warning message", "the request has no globalRanNodeList", "the request has no taiList"]]⟩]
/-- The AMF forwards a warning to the RAN nodes of `globalRanNodeList` if the request has this list; without it, to the nodes of the RAT in `ratSelector` that serve the tracking areas of `taiList`, if there is this one; and without both lists, to all the nodes of this RAT that are attached. -/
abbrev warningGoesToItsNodes : Rule (AmfDeed "warning goes to its nodes") where
  sources := [⟨"29.518", "5.2.2.4.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue warningGoesToItsNodesCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "forwards the message to the nodes in globalRanNodeList", told := [("it accepts a request that transfers a warning message", true), ("the request has globalRanNodeList", true)], done := true }
  broken := { nfType := "AMF", deed := "forwards the message to all attached nodes of the RAT in ratSelector", told := [("it accepts a request that transfers a warning message", true), ("the request has no globalRanNodeList", true), ("the request has no taiList", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningGoesToItsNodes.watch : Watch warningGoesToItsNodes where read := amfDeeds "warning goes to its nodes"

/-- To which nodes it does not go. -/
def warningGoesNowhereElseCases : List CommonDuty := [
  ⟨"forwards the message to this RAN node", [["it accepts a request that transfers a warning message", "the request has globalRanNodeList", "the node is not in globalRanNodeList"], ["it accepts a request that transfers a warning message", "the request has no globalRanNodeList", "the node is not of the RAT in ratSelector"], ["it accepts a request that transfers a warning message", "the request has no globalRanNodeList", "the request has taiList", "the node serves none of the tracking areas in taiList"]]⟩]
/-- A warning does not go to a RAN node outside the list of nodes, when there is this list; without it, not to a node of the other RAT, nor to one that serves none of the tracking areas listed. -/
abbrev warningGoesNowhereElse : Rule (AmfDeed "warning goes nowhere else") where
  sources := [⟨"29.518", "5.2.2.4.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue warningGoesNowhereElseCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "forwards the message to this RAN node", told := [("it accepts a request that transfers a warning message", true), ("the request has globalRanNodeList", true), ("the node is not in globalRanNodeList", true)], done := false }
  broken := { nfType := "AMF", deed := "forwards the message to this RAN node", told := [("it accepts a request that transfers a warning message", true), ("the request has globalRanNodeList", true), ("the node is not in globalRanNodeList", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningGoesNowhereElse.watch : Watch warningGoesNowhereElse where read := amfDeeds "warning goes nowhere else"

/-- In which message. -/
def ranInformationIsForwardedCases : List CommonDuty := [
  ⟨"forwards the SON Configuration Transfer IE to the target NG-RAN in a Downlink RAN Configuration Transfer", [["it accepts a request that transfers RAN configuration information"]]⟩,
  ⟨"forwards the RIM Information Transfer IE to the target NG-RAN in a Downlink RIM Information Transfer", [["it accepts a request that transfers RIM information"]]⟩]
/-- The target AMF forwards to the target NG-RAN the information about the configuration in a Downlink RAN Configuration Transfer message of NGAP, and the RIM information in a Downlink RIM Information Transfer message. -/
abbrev ranInformationIsForwarded : Rule (AmfDeed "ran information is forwarded") where
  sources := [⟨"29.518", "5.2.2.4.1.4"⟩, ⟨"29.518", "5.2.2.4.1.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue ranInformationIsForwardedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "forwards the SON Configuration Transfer IE to the target NG-RAN in a Downlink RAN Configuration Transfer", told := [("it accepts a request that transfers RAN configuration information", true)], done := true }
  broken := { nfType := "AMF", deed := "forwards the RIM Information Transfer IE to the target NG-RAN in a Downlink RIM Information Transfer", told := [("it accepts a request that transfers RIM information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranInformationIsForwarded.watch : Watch ranInformationIsForwarded where read := amfDeeds "ran information is forwarded"

/-! ## The answers -/

/-- The codes of success. -/
def nonUeSuccessHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"NonUeN2MessageTransfer", [[]], [], [200]⟩,
  ⟨"NonUeN2InfoSubscribe", [[]], [], [201]⟩,
  ⟨"NonUeN2InfoUnSubscribe", [[]], [], [204]⟩]
/-- A request that succeeds is answered with the code of its operation: 200 for a transfer, 201 for a subscription, 204 for the end of a subscription. -/
abbrev nonUeSuccessHasItsCode : Rule (AmfSent "non ue success has its code") where
  sources := [⟨"29.518", "5.2.2.4.1.1"⟩, ⟨"29.518", "5.2.2.4.2.1"⟩, ⟨"29.518", "5.2.2.4.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers nonUeSuccessHasItsCodeCodes).isEmpty
  demands x := (x.answers nonUeSuccessHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\"}" }
  broken := { sent := procedureAnswer "NonUeN2InfoUnSubscribe" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeSuccessHasItsCode.watch : Watch nonUeSuccessHasItsCode where read := amfMessages "non ue success has its code"

/-- What each answer has. -/
def nonUeAnswersHaveTheirContentContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 200, [[]], [], [], ["result"], []⟩,
  ⟨"NonUeN2InfoSubscribe", 201, [[]], [], [], ["(header)", "location"], []⟩]
/-- The answer to a transfer has the result of N2InformationTransferRspData, and that to a subscription has the URI of the new subscription in its Location header. -/
abbrev nonUeAnswersHaveTheirContent : Rule (AmfSent "non ue answers have their content") where
  sources := [⟨"29.518", "5.2.2.4.1.1"⟩, ⟨"29.518", "5.2.2.4.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents nonUeAnswersHaveTheirContentContents).isEmpty
  demands x := (x.contents nonUeAnswersHaveTheirContentContents).all x.contains
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\"}" }
  broken := { sent := procedureAnswer "NonUeN2InfoSubscribe" 201 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeAnswersHaveTheirContent.watch : Watch nonUeAnswersHaveTheirContent where read := amfMessages "non ue answers have their content"

/-- What the answer means. -/
def endedNonUeSubscriptionIsDeletedCases : List CommonDuty := [
  ⟨"has deleted the subscription resource", [["it answers 204 to NonUeN2InfoUnSubscribe"]]⟩]
/-- When the AMF answers that it accepts the end of a subscription to this information, it has deleted the subscription. -/
abbrev endedNonUeSubscriptionIsDeleted : Rule (AmfDeed "ended non ue subscription is deleted") where
  sources := [⟨"29.518", "5.2.2.4.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue endedNonUeSubscriptionIsDeletedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "has deleted the subscription resource", told := [("it answers 204 to NonUeN2InfoUnSubscribe", true)], done := true }
  broken := { nfType := "AMF", deed := "has deleted the subscription resource", told := [("it answers 204 to NonUeN2InfoUnSubscribe", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedNonUeSubscriptionIsDeleted.watch : Watch endedNonUeSubscriptionIsDeleted where read := amfDeeds "ended non ue subscription is deleted"

/-- The result for NRPPa. -/
def nrppaResultIsToldContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 200, [["the NRPPa transfer has begun towards all the RAN nodes of the request"]], [], [(["n2Information", "n2InformationClass"], "NRPPa")], ["result"], ["N2_INFO_TRANSFER_INITIATED"]⟩,
  ⟨"NonUeN2MessageTransfer", 200, [["the NRPPa transfer has failed for a part of the RAN nodes of the request"]], [], [(["n2Information", "n2InformationClass"], "NRPPa")], ["result"], ["PARTIAL_N2_INFO_TRANSFER"]⟩,
  ⟨"NonUeN2MessageTransfer", 200, [["the NRPPa transfer has failed for a part of the RAN nodes of the request"]], [], [(["n2Information", "n2InformationClass"], "NRPPa")], ["nrppaRspPerNgranList", "*", "ngranId"], []⟩,
  ⟨"NonUeN2MessageTransfer", 200, [["the NRPPa transfer has failed for a part of the RAN nodes of the request"]], [], [(["n2Information", "n2InformationClass"], "NRPPa")], ["nrppaRspPerNgranList", "*", "cause"], []⟩]
/-- The answer to a transfer of NRPPa information says in `result` whether it began towards all the RAN nodes, `N2_INFO_TRANSFER_INITIATED`, or failed for a part of them, `PARTIAL_N2_INFO_TRANSFER`. In the second case `nrppaRspPerNgranList` has the cause of the failure for each of these nodes. -/
abbrev nrppaResultIsTold : Rule (AmfSent "nrppa result is told") where
  sources := [⟨"29.518", "5.2.2.4.1.2"⟩, ⟨"29.518", "5.2.2.4.1.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents nrppaResultIsToldContents).isEmpty
  demands x := (x.contents nrppaResultIsToldContents).all x.contains
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\"}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"NRPPa\"}}"), told := [("the NRPPa transfer has begun towards all the RAN nodes of the request", true)] }
  broken := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 (asked := "{\"n2Information\":{\"n2InformationClass\":\"NRPPa\"}}"), told := [("the NRPPa transfer has failed for a part of the RAN nodes of the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrppaResultIsTold.watch : Watch nrppaResultIsTold where read := amfMessages "nrppa result is told"

/-- What the confirmation has. -/
def warningAnswerHasItsElementsContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 200, [[]], [], [(["n2Information", "n2InformationClass"], "PWS")], ["pwsRspData", "ngapMessageType"], []⟩,
  ⟨"NonUeN2MessageTransfer", 200, [[]], [], [(["n2Information", "n2InformationClass"], "PWS")], ["pwsRspData", "serialNumber"], []⟩,
  ⟨"NonUeN2MessageTransfer", 200, [[]], [], [(["n2Information", "n2InformationClass"], "PWS")], ["pwsRspData", "messageIdentifier"], []⟩]
/-- The answer to a warning has the mandatory elements of the confirmation of 23.041: the type of the message, the serial number and the message identifier. -/
abbrev warningAnswerHasItsElements : Rule (AmfSent "warning answer has its elements") where
  sources := [⟨"29.518", "5.2.2.4.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents warningAnswerHasItsElementsContents).isEmpty
  demands x := (x.contents warningAnswerHasItsElementsContents).all x.contains
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\",\"pwsRspData\":{\"ngapMessageType\":51,\"serialNumber\":7,\"messageIdentifier\":4370}}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"PWS\"}}") }
  broken := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 (asked := "{\"n2Information\":{\"n2InformationClass\":\"PWS\"}}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningAnswerHasItsElements.watch : Watch warningAnswerHasItsElements where read := amfMessages "warning answer has its elements"

/-- What it may add. -/
def stopAnswerMayListUnknownAreasContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 200, [["the request stops a warning"]], [], [(["n2Information", "n2InformationClass"], "PWS")], ["pwsRspData", "unknownTaiList"], []⟩]
/-- The answer to the stop of a warning may also list the tracking areas that the AMF does not know. -/
abbrev stopAnswerMayListUnknownAreas : Rule (AmfSent "stop answer may list unknown areas") where
  sources := [⟨"29.518", "5.2.2.4.1.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents stopAnswerMayListUnknownAreasContents).isEmpty
  demands x := (x.contents stopAnswerMayListUnknownAreasContents).all x.contains
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\",\"pwsRspData\":{\"ngapMessageType\":51,\"serialNumber\":7,\"messageIdentifier\":4370,\"unknownTaiList\":{\"x\":1}}}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"PWS\"}}"), told := [("the request stops a warning", true)] }
  broken := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 (asked := "{\"n2Information\":{\"n2InformationClass\":\"PWS\"}}"), told := [("the request stops a warning", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopAnswerMayListUnknownAreas.watch : Watch stopAnswerMayListUnknownAreas where read := amfMessages "stop answer may list unknown areas"

/-- When this is told. -/
def missingWarningSubscriptionShouldBeToldContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 200, [["the consumer has no subscription to N2 information about warnings at the AMF"]], [], [(["n2Information", "n2InformationClass"], "PWS"), (["n2Information", "pwsInfo", "sendRanResponse"], "true")], ["pwsRspData", "n2PwsSubMissInd"], ["true"]⟩]
/-- When the request wants the answers of the RAN (`sendRanResponse` true) and the consumer has no subscription to this information at the AMF, the answer should have `n2PwsSubMissInd` with the value true. -/
abbrev missingWarningSubscriptionShouldBeTold : Rule (AmfSent "missing warning subscription should be told") where
  sources := [⟨"29.518", "5.2.2.4.1.3"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents missingWarningSubscriptionShouldBeToldContents).isEmpty
  demands x := (x.contents missingWarningSubscriptionShouldBeToldContents).all x.contains
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\",\"pwsRspData\":{\"ngapMessageType\":51,\"serialNumber\":7,\"messageIdentifier\":4370,\"n2PwsSubMissInd\":true}}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"PWS\",\"pwsInfo\":{\"sendRanResponse\":true}}}"), told := [("the consumer has no subscription to N2 information about warnings at the AMF", true)] }
  broken := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 (asked := "{\"n2Information\":{\"n2InformationClass\":\"PWS\",\"pwsInfo\":{\"sendRanResponse\":true}}}"), told := [("the consumer has no subscription to N2 information about warnings at the AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingWarningSubscriptionShouldBeTold.watch : Watch missingWarningSubscriptionShouldBeTold where read := amfMessages "missing warning subscription should be told"

/-- When this is not told. -/
def presentWarningSubscriptionIsNotToldMissingContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 200, [["the consumer has a subscription to N2 information about warnings at the AMF"]], [], [(["n2Information", "n2InformationClass"], "PWS")], ["pwsRspData", "n2PwsSubMissInd"], ["true"]⟩]
/-- It does not have `n2PwsSubMissInd` with the value true when the consumer has this subscription. -/
abbrev presentWarningSubscriptionIsNotToldMissing : Rule (AmfSent "present warning subscription is not told missing") where
  sources := [⟨"29.518", "5.2.2.4.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents presentWarningSubscriptionIsNotToldMissingContents).isEmpty
  demands x := (x.contents presentWarningSubscriptionIsNotToldMissingContents).all fun r => !x.contains r
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\",\"pwsRspData\":{\"ngapMessageType\":51,\"serialNumber\":7,\"messageIdentifier\":4370}}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"PWS\"}}"), told := [("the consumer has a subscription to N2 information about warnings at the AMF", true)] }
  broken := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"pwsRspData\":{\"n2PwsSubMissInd\":true}}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"PWS\"}}"), told := [("the consumer has a subscription to N2 information about warnings at the AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presentWarningSubscriptionIsNotToldMissing.watch : Watch presentWarningSubscriptionIsNotToldMissing where read := amfMessages "present warning subscription is not told missing"

/-- When there may be a list. -/
def timingAnswerMayTellTheFailuresContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 200, [["the AMF received a Timing Synchronization Status Failure from a RAN node"], ["the AMF received a Timing Synchronization Status Response with criticality diagnostics"], ["the AMF is unable to reach a RAN node"]], [], [(["n2Information", "n2InformationClass"], "TSS")], ["tssRspPerNgranList"], []⟩]
/-- The answer to a timing request may have a list by RAN node when the AMF received a failure, or a response with criticality diagnostics, from some of them, or cannot reach some. -/
abbrev timingAnswerMayTellTheFailures : Rule (AmfSent "timing answer may tell the failures") where
  sources := [⟨"29.518", "5.2.2.4.1.7"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents timingAnswerMayTellTheFailuresContents).isEmpty
  demands x := (x.contents timingAnswerMayTellTheFailuresContents).all x.contains
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\",\"tssRspPerNgranList\":{\"x\":1}}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"TSS\"}}"), told := [("the AMF received a Timing Synchronization Status Failure from a RAN node", true)] }
  broken := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 (asked := "{\"n2Information\":{\"n2InformationClass\":\"TSS\"}}"), told := [("the AMF received a Timing Synchronization Status Failure from a RAN node", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingAnswerMayTellTheFailures.watch : Watch timingAnswerMayTellTheFailures where read := amfMessages "timing answer may tell the failures"

/-- When there is none. -/
def timingAnswerTellsNoOtherResponseContents : List ProcedureContent := [
  ⟨"NonUeN2MessageTransfer", 200, [["no RAN node is out of reach, has failed, or has answered with criticality diagnostics"]], [], [(["n2Information", "n2InformationClass"], "TSS")], ["tssRspPerNgranList"], []⟩]
/-- The answer to a timing request has no such list when none of this has happened. -/
abbrev timingAnswerTellsNoOtherResponse : Rule (AmfSent "timing answer tells no other response") where
  sources := [⟨"29.518", "5.2.2.4.1.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents timingAnswerTellsNoOtherResponseContents).isEmpty
  demands x := (x.contents timingAnswerTellsNoOtherResponseContents).all fun r => !x.contains r
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"result\":\"N2_INFO_TRANSFER_INITIATED\"}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"TSS\"}}"), told := [("no RAN node is out of reach, has failed, or has answered with criticality diagnostics", true)] }
  broken := { sent := procedureAnswer "NonUeN2MessageTransfer" 200 "{\"tssRspPerNgranList\":{\"x\":1}}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"TSS\"}}"), told := [("no RAN node is out of reach, has failed, or has answered with criticality diagnostics", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingAnswerTellsNoOtherResponse.watch : Watch timingAnswerTellsNoOtherResponse where read := amfMessages "timing answer tells no other response"

/-- When they are sent. -/
def laterTimingResponsesAreNotifiedCases : List CommonDuty := [
  ⟨"sends the further information for the TSCTSF in NonUeN2InfoNotify", [["it has answered the timing request with 200", "a further RAN node sent a failure, or a response with criticality diagnostics", "the TSCTSF has subscribed to timing synchronization status information"]]⟩]
/-- When more such responses come after the answer 200, and the TSCTSF has subscribed to timing information, the AMF sends them to it in notifications NonUeN2InfoNotify. -/
abbrev laterTimingResponsesAreNotified : Rule (AmfDeed "later timing responses are notified") where
  sources := [⟨"29.518", "5.2.2.4.1.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue laterTimingResponsesAreNotifiedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the further information for the TSCTSF in NonUeN2InfoNotify", told := [("it has answered the timing request with 200", true), ("a further RAN node sent a failure, or a response with criticality diagnostics", true), ("the TSCTSF has subscribed to timing synchronization status information", true)], done := true }
  broken := { nfType := "AMF", deed := "sends the further information for the TSCTSF in NonUeN2InfoNotify", told := [("it has answered the timing request with 200", true), ("a further RAN node sent a failure, or a response with criticality diagnostics", true), ("the TSCTSF has subscribed to timing synchronization status information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterTimingResponsesAreNotified.watch : Watch laterTimingResponsesAreNotified where read := amfDeeds "later timing responses are notified"

/-- The codes and the application errors, from the tables of 6.1.3.8 to 6.1.3.10. -/
def nonUeFailures : List ProcedureFailure := [
  commFailureRow .transferNonUe "error",
  commFailureRow .subscribeNonUe,
  commFailureRow .unsubscribeNonUe]
/-- A request on this information that fails or is redirected is answered with a code that the table of its operation lists (`nonUeFailures`), or with an error code that 29.500 makes mandatory for the method. -/
abbrev failedNonUeRequestHasAListedCode : Rule (AmfSent "failed non ue request has alisted code") where
  sources := [⟨"29.518", "5.2.2.4.1.1"⟩, ⟨"29.518", "5.2.2.4.2.1"⟩, ⟨"29.518", "5.2.2.4.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures nonUeFailures).isEmpty
  demands x := (x.failures nonUeFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 404 "{\"error\":{\"cause\":\"CONTEXT_NOT_FOUND\"}}" }
  broken := { sent := procedureAnswer "NonUeN2InfoUnSubscribe" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedNonUeRequestHasAListedCode.watch : Watch failedNonUeRequestHasAListedCode where read := amfMessages "failed non ue request has alisted code"

/-- An answer 4xx or 5xx has problem details, in `error` of an N2InformationTransferError for a transfer. With a code for which the table has application errors, their cause is one of these, or one that 29.500 has for the code. -/
abbrev failedNonUeRequestIsExplained : Rule (AmfSent "failed non ue request is explained") where
  sources := [⟨"29.518", "5.2.2.4.1.1"⟩, ⟨"29.518", "5.2.2.4.2.1"⟩, ⟨"29.518", "5.2.2.4.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && !(x.failures nonUeFailures).isEmpty
  demands x := (x.failures nonUeFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 404 "{\"error\":{\"cause\":\"CONTEXT_NOT_FOUND\"}}" }
  broken := { sent := procedureAnswer "NonUeN2InfoUnSubscribe" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedNonUeRequestIsExplained.watch : Watch failedNonUeRequestIsExplained where read := amfMessages "failed non ue request is explained"

/-- A failed transfer of NRPPa information also has what is known of the error of each RAN node, in `nrppaErrorInfo`, and a failed warning the information about it, such as its cause, in `pwsErrorInfo`. -/
abbrev failedNonUeTransferHasItsDetails : Rule (AmfSent "failed non ue transfer has its details") where
  sources := [⟨"29.518", "5.2.2.4.1.2"⟩, ⟨"29.518", "5.2.2.4.1.6"⟩, ⟨"29.518", "5.2.2.4.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && (x.asked (["n2Information", "n2InformationClass"], "NRPPa") && x.is "it has NRPPa error information of RAN nodes" || x.asked (["n2Information", "n2InformationClass"], "PWS") && x.is "it has information about the failure of the warning") && x.procedureIn ["NonUeN2MessageTransfer"]
  demands x := if x.asked (["n2Information", "n2InformationClass"], "NRPPa") then x.shows (["nrppaErrorInfo"], "") else x.shows (["pwsErrorInfo"], "")
  respected := { sent := procedureAnswer "NonUeN2MessageTransfer" 403 "{\"error\":{\"cause\":\"UNSPECIFIED\"},\"nrppaErrorInfo\":[{\"ngranId\":{}}]}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"NRPPa\"}}"), told := [("it has NRPPa error information of RAN nodes", true)] }
  broken := { sent := procedureAnswer "NonUeN2MessageTransfer" 403 "{\"error\":{\"cause\":\"UNSPECIFIED\"}}" (asked := "{\"n2Information\":{\"n2InformationClass\":\"PWS\"}}"), told := [("it has information about the failure of the warning", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedNonUeTransferHasItsDetails.watch : Watch failedNonUeTransferHasItsDetails where read := amfMessages "failed non ue transfer has its details"

/-! ## Subscriptions -/

/-- Who may subscribe. -/
def nonUeInformationMayBeSubscribedToCases : List CommonDuty := [
  ⟨"subscribes with NonUeN2InfoSubscribe", [["it wants N2 information of a certain class that belongs to no UE"]]⟩]
/-- A network function such as a CBCF, a PWS-IWF or a TSCTSF may subscribe to N2 information of a certain class that belongs to no UE. -/
abbrev nonUeInformationMayBeSubscribedTo : Rule (AmfDeed "non ue information may be subscribed to") where
  sources := [⟨"29.518", "5.2.2.4.2.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue nonUeInformationMayBeSubscribedToCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "subscribes with NonUeN2InfoSubscribe", told := [("it wants N2 information of a certain class that belongs to no UE", true)], done := true }
  broken := { nfType := "SMF", deed := "subscribes with NonUeN2InfoSubscribe", told := [("it wants N2 information of a certain class that belongs to no UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeInformationMayBeSubscribedTo.watch : Watch nonUeInformationMayBeSubscribedTo where read := amfDeeds "non ue information may be subscribed to"

/-- When they subscribe. -/
def warningInformationIsSubscribedToCases : List CommonDuty := [
  ⟨"subscribes with NonUeN2InfoSubscribe", [["it is to be notified of N2 information of the class PWS, PWS-BCAL or PWS-RF"]]⟩]
/-- A CBCF or a PWS-IWF subscribes with NonUeN2InfoSubscribe to be notified of the N2 information of the classes `PWS`, `PWS-BCAL` or `PWS-RF`. -/
abbrev warningInformationIsSubscribedTo : Rule (AmfDeed "warning information is subscribed to") where
  sources := [⟨"29.518", "5.2.2.4.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && ["CBCF", "PWS-IWF"].contains x.nfType && x.isDue warningInformationIsSubscribedToCases
  demands x := x.done
  respected := { nfType := "CBCF", deed := "subscribes with NonUeN2InfoSubscribe", told := [("it is to be notified of N2 information of the class PWS, PWS-BCAL or PWS-RF", true)], done := true }
  broken := { nfType := "CBCF", deed := "subscribes with NonUeN2InfoSubscribe", told := [("it is to be notified of N2 information of the class PWS, PWS-BCAL or PWS-RF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningInformationIsSubscribedTo.watch : Watch warningInformationIsSubscribedTo where read := amfDeeds "warning information is subscribed to"

/-- What a subscription has. -/
def nonUeSubscriptionHasItsContentContents : List ProcedureContent := [
  ⟨"NonUeN2InfoSubscribe", 0, [[]], [], [], ["n2InformationClass"], []⟩,
  ⟨"NonUeN2InfoSubscribe", 0, [[]], [], [], ["n2NotifyCallbackUri"], []⟩]
/-- A subscription has the class of the N2 information and the URI for the notification. -/
abbrev nonUeSubscriptionHasItsContent : Rule (AmfSent "non ue subscription has its content") where
  sources := [⟨"29.518", "5.2.2.4.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents nonUeSubscriptionHasItsContentContents).isEmpty
  demands x := (x.contents nonUeSubscriptionHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "NonUeN2InfoSubscribe" "{\"n2InformationClass\":\"TSS\",\"n2NotifyCallbackUri\":\"http://smf1.example.com/notify/7\"}" }
  broken := { sent := procedureAsk "NonUeN2InfoSubscribe" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeSubscriptionHasItsContent.watch : Watch nonUeSubscriptionHasItsContent where read := amfMessages "non ue subscription has its content"

/-- When the identity may be there. -/
def warningSubscriptionMayNameItsConsumerContents : List ProcedureContent := [
  ⟨"NonUeN2InfoSubscribe", 0, [["more than one CBCF or PWS-IWF is deployed in the network"]], [(["n2InformationClass"], "PWS")], [], ["nfId"], []⟩,
  ⟨"NonUeN2InfoSubscribe", 0, [["more than one CBCF or PWS-IWF is deployed in the network"]], [(["n2InformationClass"], "PWS-BCAL")], [], ["nfId"], []⟩,
  ⟨"NonUeN2InfoSubscribe", 0, [["more than one CBCF or PWS-IWF is deployed in the network"]], [(["n2InformationClass"], "PWS-RF")], [], ["nfId"], []⟩]
/-- When the network has more than one CBCF or PWS-IWF, a subscription to information about warnings may have the instance identity of its consumer. -/
abbrev warningSubscriptionMayNameItsConsumer : Rule (AmfSent "warning subscription may name its consumer") where
  sources := [⟨"29.518", "5.2.2.4.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents warningSubscriptionMayNameItsConsumerContents).isEmpty
  demands x := (x.contents warningSubscriptionMayNameItsConsumerContents).all x.contains
  respected := { sent := procedureAsk "NonUeN2InfoSubscribe" "{\"n2InformationClass\":\"PWS\",\"n2NotifyCallbackUri\":\"http://smf1.example.com/notify/7\",\"nfId\":{\"x\":1}}", told := [("more than one CBCF or PWS-IWF is deployed in the network", true)] }
  broken := { sent := procedureAsk "NonUeN2InfoSubscribe" "{\"n2InformationClass\":\"PWS-RF\"}", told := [("more than one CBCF or PWS-IWF is deployed in the network", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningSubscriptionMayNameItsConsumer.watch : Watch warningSubscriptionMayNameItsConsumer where read := amfMessages "warning subscription may name its consumer"

/-- When the identity is not there. -/
def singleConsumerIsNotNamedContents : List ProcedureContent := [
  ⟨"NonUeN2InfoSubscribe", 0, [["one CBCF or PWS-IWF alone is deployed in the network"]], [(["n2InformationClass"], "PWS")], [], ["nfId"], []⟩,
  ⟨"NonUeN2InfoSubscribe", 0, [["one CBCF or PWS-IWF alone is deployed in the network"]], [(["n2InformationClass"], "PWS-BCAL")], [], ["nfId"], []⟩,
  ⟨"NonUeN2InfoSubscribe", 0, [["one CBCF or PWS-IWF alone is deployed in the network"]], [(["n2InformationClass"], "PWS-RF")], [], ["nfId"], []⟩]
/-- With one CBCF or PWS-IWF in the network, such a subscription does not have this identity. -/
abbrev singleConsumerIsNotNamed : Rule (AmfSent "single consumer is not named") where
  sources := [⟨"29.518", "5.2.2.4.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents singleConsumerIsNotNamedContents).isEmpty
  demands x := (x.contents singleConsumerIsNotNamedContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "NonUeN2InfoSubscribe" "{\"n2InformationClass\":\"PWS\",\"n2NotifyCallbackUri\":\"http://smf1.example.com/notify/7\"}", told := [("one CBCF or PWS-IWF alone is deployed in the network", true)] }
  broken := { sent := procedureAsk "NonUeN2InfoSubscribe" "{\"n2InformationClass\":\"PWS-RF\",\"nfId\":{\"x\":1}}", told := [("one CBCF or PWS-IWF alone is deployed in the network", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleConsumerIsNotNamed.watch : Watch singleConsumerIsNotNamed where read := amfMessages "single consumer is not named"

/-- What the AMF may do. -/
def warningSubscriptionsMayBeKeptApartCases : List CommonDuty := [
  ⟨"stores the NF instance identity in the subscription", [["the subscription to N2 information about warnings has the identity of its consumer"]]⟩,
  ⟨"finds with the stored identity whether the consumer that asks for a transfer has subscribed", [["it stored the NF instance identity in the subscription"]]⟩,
  ⟨"removes the older subscription", [["it accepts a subscription to N2 information about warnings", "the older subscription has the same consumer, by its NF instance identity", "the older subscription is for the same class"]]⟩]
/-- The AMF may store the instance identity of the consumer with the subscription, and find with it whether the CBCF or PWS-IWF that asks for a transfer has subscribed to the information. It may remove an older subscription of the same consumer to the same class once it accepts a new one. -/
abbrev warningSubscriptionsMayBeKeptApart : Rule (AmfDeed "warning subscriptions may be kept apart") where
  sources := [⟨"29.518", "5.2.2.4.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue warningSubscriptionsMayBeKeptApartCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "stores the NF instance identity in the subscription", told := [("the subscription to N2 information about warnings has the identity of its consumer", true)], done := true }
  broken := { nfType := "AMF", deed := "removes the older subscription", told := [("it accepts a subscription to N2 information about warnings", true), ("the older subscription has the same consumer, by its NF instance identity", true), ("the older subscription is for the same class", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningSubscriptionsMayBeKeptApart.watch : Watch warningSubscriptionsMayBeKeptApart where read := amfDeeds "warning subscriptions may be kept apart"

/-- Which ones stay. -/
def onlyDuplicatesAreRemovedCases : List CommonDuty := [
  ⟨"removes the older subscription", [["it accepts a subscription to N2 information about warnings", "the older subscription has another consumer"], ["it accepts a subscription to N2 information about warnings", "the older subscription is for another class"]]⟩]
/-- With a new subscription the AMF does not remove an older one of another consumer or for another class. -/
abbrev onlyDuplicatesAreRemoved : Rule (AmfDeed "only duplicates are removed") where
  sources := [⟨"29.518", "5.2.2.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue onlyDuplicatesAreRemovedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "removes the older subscription", told := [("it accepts a subscription to N2 information about warnings", true), ("the older subscription has another consumer", true)], done := false }
  broken := { nfType := "AMF", deed := "removes the older subscription", told := [("it accepts a subscription to N2 information about warnings", true), ("the older subscription has another consumer", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyDuplicatesAreRemoved.watch : Watch onlyDuplicatesAreRemoved where read := amfDeeds "only duplicates are removed"

/-! ## Notifications -/

/-- The occasions. -/
def nonUeInformationIsNotifiedCases : List CommonDuty := [
  ⟨"notifies the N2 information with NonUeN2InfoNotify", [["it received network assistance data from the access network", "the consumer has subscribed to this N2 information"], ["it received information about warnings from the access network", "the consumer has subscribed to this N2 information"], ["it received information about the broadcast of assistance data from the access network", "the consumer has subscribed to this N2 information"], ["it received timing synchronization status information from the access network", "the consumer has subscribed to this N2 information"]]⟩]
/-- The AMF notifies with NonUeN2InfoNotify the N2 information of the access network that belongs to no UE and that a consumer subscribed to: assistance data for an LMF, also in the broadcast of assistance data, information about warnings and about timing. -/
abbrev nonUeInformationIsNotified : Rule (AmfDeed "non ue information is notified") where
  sources := [⟨"29.518", "5.2.2.4.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue nonUeInformationIsNotifiedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the N2 information with NonUeN2InfoNotify", told := [("it received network assistance data from the access network", true), ("the consumer has subscribed to this N2 information", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the N2 information with NonUeN2InfoNotify", told := [("it received network assistance data from the access network", true), ("the consumer has subscribed to this N2 information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeInformationIsNotified.watch : Watch nonUeInformationIsNotified where read := amfDeeds "non ue information is notified"

/-- What the notification has. -/
def nonUeNoticeHasItsInformationContents : List ProcedureContent := [
  ⟨"NonUeN2InfoNotify", 0, [[]], [], [], ["n2NotifySubscriptionId"], []⟩,
  ⟨"NonUeN2InfoNotify", 0, [[]], [], [], ["n2InfoContainer"], []⟩,
  ⟨"NonUeN2InfoNotify", 0, [["the notification is for the location services"]], [], [], ["n2InfoContainer", "nrppaInfo"], []⟩,
  ⟨"NonUeN2InfoNotify", 0, [["the notification is about warnings"]], [], [], ["n2InfoContainer", "pwsInfo"], []⟩]
/-- The notification has the identity of the subscription and the N2 information that was subscribed to: network assistance data for the location services, and information about warnings for these. -/
abbrev nonUeNoticeHasItsInformation : Rule (AmfSent "non ue notice has its information") where
  sources := [⟨"29.518", "5.2.2.4.4.1"⟩, ⟨"29.518", "5.2.2.4.4.2"⟩, ⟨"29.518", "5.2.2.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents nonUeNoticeHasItsInformationContents).isEmpty
  demands x := (x.contents nonUeNoticeHasItsInformationContents).all x.contains
  respected := { sent := procedureAsk "NonUeN2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"NRPPa\"}}" }
  broken := { sent := procedureAsk "NonUeN2InfoNotify", told := [("the notification is about warnings", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeNoticeHasItsInformation.watch : Watch nonUeNoticeHasItsInformation where read := amfMessages "non ue notice has its information"

/-- The code of success. -/
def nonUeNoticeIsAcknowledgedCodes : List ProcedureAnswer := [
  ⟨"NonUeN2InfoNotify", [[]], [], [204]⟩]
/-- The consumer that accepts the notification answers 204. -/
abbrev nonUeNoticeIsAcknowledged : Rule (AmfSent "non ue notice is acknowledged") where
  sources := [⟨"29.518", "5.2.2.4.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isSuccess && !(x.answers nonUeNoticeIsAcknowledgedCodes).isEmpty
  demands x := (x.answers nonUeNoticeIsAcknowledgedCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "NonUeN2InfoNotify" 204 }
  broken := { sent := procedureAnswer "NonUeN2InfoNotify" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeNoticeIsAcknowledged.watch : Watch nonUeNoticeIsAcknowledged where read := amfMessages "non ue notice is acknowledged"

/-- The operations of this rule. -/
def nonUeAcknowledgementHasNoContentOperations : List String := ["NonUeN2InfoNotify"]
/-- The answer 204 to the notification has no content. -/
abbrev nonUeAcknowledgementHasNoContent : Rule (AmfSent "non ue acknowledgement has no content") where
  sources := [⟨"29.518", "5.2.2.4.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isSuccess && x.status != 200 && x.procedureIn nonUeAcknowledgementHasNoContentOperations
  demands x := x.sent.body.isEmpty
  respected := { sent := procedureAnswer "NonUeN2InfoNotify" 204 }
  broken := { sent := procedureAnswer "NonUeN2InfoNotify" 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUeAcknowledgementHasNoContent.watch : Watch nonUeAcknowledgementHasNoContent where read := amfMessages "non ue acknowledgement has no content"

/-- The codes, from the table. -/
def nonUeNoticeFailures : List ProcedureFailure := [
  commFailureRow .notifyNonUe]
/-- A notification that fails or is redirected is answered with a code of the table of 6.1.5.3.3.1 (`nonUeNoticeFailures`), or with an error code that 29.500 makes mandatory for a POST. -/
abbrev refusedNonUeNoticeHasAListedCode : Rule (AmfSent "refused non ue notice has alisted code") where
  sources := [⟨"29.518", "5.2.2.4.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.failures nonUeNoticeFailures).isEmpty
  demands x := (x.failures nonUeNoticeFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "NonUeN2InfoNotify" 400 "{\"cause\":\"INVALID_MSG_FORMAT\"}" }
  broken := { sent := procedureAnswer "NonUeN2InfoNotify" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedNonUeNoticeHasAListedCode.watch : Watch refusedNonUeNoticeHasAListedCode where read := amfMessages "refused non ue notice has alisted code"

/-- An answer 4xx or 5xx to the notification has problem details; the table names no application error of its own. -/
abbrev refusedNonUeNoticeIsExplained : Rule (AmfSent "refused non ue notice is explained") where
  sources := [⟨"29.518", "5.2.2.4.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && 400 ≤ x.status && !(x.failures nonUeNoticeFailures).isEmpty
  demands x := (x.failures nonUeNoticeFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "NonUeN2InfoNotify" 400 "{\"cause\":\"INVALID_MSG_FORMAT\"}" }
  broken := { sent := procedureAnswer "NonUeN2InfoNotify" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedNonUeNoticeIsExplained.watch : Watch refusedNonUeNoticeIsExplained where read := amfMessages "refused non ue notice is explained"

/-- When the AMF has no URI for the assistance data, it gets the profile of the consumer, such as an LMF, from the NRF, with the instance identity that came with the transfer that asked for the data or for their broadcast. If the identity of a service instance came too, it finds this instance. It takes the URI from the default subscription with the type `N2_INFORMATION` and the class NRPPa. `known`: the type and the class that it uses. -/
abbrev assistanceDataFindTheLmf : Rule (AmfDeed "assistance data find the lmf") where
  sources := [⟨"29.518", "5.2.2.4.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.holds ["the notification is for the location services", "it has no N2 notification URI of the consumer"] && (x.deed == "retrieves the NF profile from the NRF with the NF instance identity received in NonUeN2MessageTransfer" || x.deed == "identifies the service instance of the consumer" && x.holds ["a service instance identity was received in NonUeN2MessageTransfer"] || x.deed == "fetches the notification URI from a default notification subscription")
  demands x := x.done && (x.deed != "fetches the notification URI from a default notification subscription" || x.knows "notification type" == ["N2_INFORMATION"] && x.knows "message class" == ["NRPPa"])
  respected := { nfType := "AMF", deed := "fetches the notification URI from a default notification subscription", told := [("the notification is for the location services", true), ("it has no N2 notification URI of the consumer", true)], known := [("notification type", "N2_INFORMATION"), ("message class", "NRPPa")], done := true }
  broken := { nfType := "AMF", deed := "retrieves the NF profile from the NRF with the NF instance identity received in NonUeN2MessageTransfer", told := [("the notification is for the location services", true), ("it has no N2 notification URI of the consumer", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistanceDataFindTheLmf.watch : Watch assistanceDataFindTheLmf where read := amfDeeds "assistance data find the lmf"

/-! ## Warnings -/

/-- What the AMF may do. -/
def areasOfAWarningMayBeForwardedCases : List CommonDuty := [
  ⟨"aggregates the area lists of the RAN nodes", [["several RAN nodes answered the same request with an area list"]]⟩,
  ⟨"forwards the lists of areas where the broadcast is completed", [["the request for the warning had the Send-Write-Replace-Warning Indication"]]⟩,
  ⟨"forwards the lists of areas where the broadcast is cancelled", [["the stop of the warning had the Send-Stop-Warning Indication"]]⟩]
/-- The AMF may put together the lists of areas that the RAN nodes answer to one request. It may forward the lists where a broadcast is completed when the request asked for the answers with its indication, and the lists where a broadcast is cancelled when the stop did. -/
abbrev areasOfAWarningMayBeForwarded : Rule (AmfDeed "areas of awarning may be forwarded") where
  sources := [⟨"29.518", "5.2.2.4.4.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue areasOfAWarningMayBeForwardedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "aggregates the area lists of the RAN nodes", told := [("several RAN nodes answered the same request with an area list", true)], done := true }
  broken := { nfType := "AMF", deed := "forwards the lists of areas where the broadcast is cancelled", told := [("the stop of the warning had the Send-Stop-Warning Indication", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areasOfAWarningMayBeForwarded.watch : Watch areasOfAWarningMayBeForwarded where read := amfDeeds "areas of awarning may be forwarded"

/-- When they stay with the AMF. -/
def areasAreForwardedOnlyWhenAskedCases : List CommonDuty := [
  ⟨"forwards the lists of areas where the broadcast is completed", [["the request for the warning had no Send-Write-Replace-Warning Indication"]]⟩,
  ⟨"forwards the lists of areas where the broadcast is cancelled", [["the stop of the warning had no Send-Stop-Warning Indication"]]⟩]
/-- The AMF does not forward the lists where a broadcast is completed, or cancelled, when the request or the stop did not have its indication. -/
abbrev areasAreForwardedOnlyWhenAsked : Rule (AmfDeed "areas are forwarded only when asked") where
  sources := [⟨"29.518", "5.2.2.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue areasAreForwardedOnlyWhenAskedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "forwards the lists of areas where the broadcast is completed", told := [("the request for the warning had no Send-Write-Replace-Warning Indication", true)], done := false }
  broken := { nfType := "AMF", deed := "forwards the lists of areas where the broadcast is cancelled", told := [("the stop of the warning had no Send-Stop-Warning Indication", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areasAreForwardedOnlyWhenAsked.watch : Watch areasAreForwardedOnlyWhenAsked where read := amfDeeds "areas are forwarded only when asked"

/-- Where they stand. -/
def nodesWithoutAnAreaAreNamedContents : List ProcedureContent := [
  ⟨"NonUeN2InfoNotify", 0, [["the request for the warning had the Send-Write-Replace-Warning Indication", "RAN nodes answered without a list of areas where the broadcast is completed"], ["the stop of the warning had the Send-Stop-Warning Indication", "RAN nodes answered without a list of areas where the broadcast is cancelled"], ["no RAN node answered with a list of areas where the broadcast is completed or cancelled"]], [], [], ["n2InfoContainer", "pwsInfo", "bcEmptyAreaList"], []⟩]
/-- A RAN node that answered without its list of areas, where the request or the stop asked for the answers with its indication, stands in `bcEmptyAreaList` of the notification. -/
abbrev nodesWithoutAnAreaAreNamed : Rule (AmfSent "nodes without an area are named") where
  sources := [⟨"29.518", "5.2.2.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents nodesWithoutAnAreaAreNamedContents).isEmpty
  demands x := (x.contents nodesWithoutAnAreaAreNamedContents).all x.contains
  respected := { sent := procedureAsk "NonUeN2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"NRPPa\",\"pwsInfo\":{\"bcEmptyAreaList\":{\"x\":1}}}}", told := [("the request for the warning had the Send-Write-Replace-Warning Indication", true), ("RAN nodes answered without a list of areas where the broadcast is completed", true)] }
  broken := { sent := procedureAsk "NonUeN2InfoNotify", told := [("the request for the warning had the Send-Write-Replace-Warning Indication", true), ("RAN nodes answered without a list of areas where the broadcast is completed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodesWithoutAnAreaAreNamed.watch : Watch nodesWithoutAnAreaAreNamed where read := amfMessages "nodes without an area are named"

/-- What is told. -/
def warningEventsReachTheirConsumerCases : List CommonDuty := [
  ⟨"sends a notification with the response and all the RAN nodes in bcEmptyAreaList", [["no RAN node answered with a list of areas where the broadcast is completed or cancelled"]]⟩,
  ⟨"forwards the Restart Indication or the Failure Indication with NonUeN2InfoNotify", [["it received a Restart Indication or a Failure Indication from a RAN node"]]⟩]
/-- The AMF tells the CBCF or the PWS-IWF of the events of the RAN. When no RAN node answered with a list of areas, it sends at least one notification with a Write-Replace Warning Response or a PWS Cancel Response and with all these nodes in `bcEmptyAreaList`. It forwards a Restart Indication and a Failure Indication. -/
abbrev warningEventsReachTheirConsumer : Rule (AmfDeed "warning events reach their consumer") where
  sources := [⟨"29.518", "5.2.2.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue warningEventsReachTheirConsumerCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends a notification with the response and all the RAN nodes in bcEmptyAreaList", told := [("no RAN node answered with a list of areas where the broadcast is completed or cancelled", true)], done := true }
  broken := { nfType := "AMF", deed := "forwards the Restart Indication or the Failure Indication with NonUeN2InfoNotify", told := [("it received a Restart Indication or a Failure Indication from a RAN node", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningEventsReachTheirConsumer.watch : Watch warningEventsReachTheirConsumer where read := amfDeeds "warning events reach their consumer"

/-! ## Timing -/

/-- Who is notified. -/
def timingStatusGoesToItsConsumerCases : List CommonDuty := [
  ⟨"notifies the consumer that the Routing ID names with NonUeN2InfoNotify", [["it received a Timing Synchronization Status Report"], ["it received a Timing Synchronization Status Failure"], ["it received a Timing Synchronization Status Response with criticality diagnostics"]]⟩]
/-- The AMF notifies the timing information that an NG-RAN node sent, a report, a failure or a response, to the consumer that its Routing ID names. -/
abbrev timingStatusGoesToItsConsumer : Rule (AmfDeed "timing status goes to its consumer") where
  sources := [⟨"29.518", "5.2.2.4.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue timingStatusGoesToItsConsumerCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the consumer that the Routing ID names with NonUeN2InfoNotify", told := [("it received a Timing Synchronization Status Report", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the consumer that the Routing ID names with NonUeN2InfoNotify", told := [("it received a Timing Synchronization Status Report", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingStatusGoesToItsConsumer.watch : Watch timingStatusGoesToItsConsumer where read := amfDeeds "timing status goes to its consumer"

/-- A notification about timing has the messages of the RAN nodes, reports, failures or responses with criticality diagnostics, or an entry for a RAN node in `tssRspPerNgranList`, or both. -/
abbrev timingNoticeHasItsReports : Rule (AmfSent "timing notice has its reports") where
  sources := [⟨"29.518", "5.2.2.4.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.is "the notification is about timing synchronization" && x.procedureIn ["NonUeN2InfoNotify"]
  demands x := x.shows (["n2InfoContainer", "tssInfo", "tssContainer"], "") || x.shows (["n2InfoContainer", "tssInfo", "tssRspPerNgranList"], "")
  respected := { sent := procedureAsk "NonUeN2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"TSS\",\"tssInfo\":{\"tssContainer\":[{}]}}}", told := [("the notification is about timing synchronization", true)] }
  broken := { sent := procedureAsk "NonUeN2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"TSS\",\"tssInfo\":{}}}", told := [("the notification is about timing synchronization", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingNoticeHasItsReports.watch : Watch timingNoticeHasItsReports where read := amfMessages "timing notice has its reports"

/-- To report that an NG-RAN node has failed, with or without a restart, or cannot be reached, the entry for this node in `tssRspPerNgranList` has the identity of the node and `ngranFailureInfo`, and nothing else. -/
abbrev failedRanNodeIsNamedAlone : Rule (AmfSent "failed ran node is named alone") where
  sources := [⟨"29.518", "5.2.2.4.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.holds [["the notification is about timing synchronization", "the AMF found that an NG-RAN node has failed or is not reachable"]] && x.procedureIn ["NonUeN2InfoNotify"]
  demands x := (placesIn ["n2InfoContainer", "tssInfo", "tssRspPerNgranList", "*"] x.json).any fun e => e.has "ngranId" && e.has "ngranFailureInfo" && (Nrf.namesIn e).all fun n => n != "tssContainer"
  respected := { sent := procedureAsk "NonUeN2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"TSS\",\"tssInfo\":{\"tssRspPerNgranList\":[{\"ngranId\":{},\"ngranFailureInfo\":\"NG_RAN_NOT_REACHABLE\"}]}}}", told := [("the notification is about timing synchronization", true), ("the AMF found that an NG-RAN node has failed or is not reachable", true)] }
  broken := { sent := procedureAsk "NonUeN2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"TSS\",\"tssInfo\":{\"tssRspPerNgranList\":[{\"ngranId\":{}}]}}}", told := [("the notification is about timing synchronization", true), ("the AMF found that an NG-RAN node has failed or is not reachable", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRanNodeIsNamedAlone.watch : Watch failedRanNodeIsNamedAlone where read := amfMessages "failed ran node is named alone"

end FiveG.Amf
