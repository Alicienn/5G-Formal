import FiveG.Amf.ProceduresServices

/-! How a network function sends N1 and N2 messages about a UE through the AMF, what the AMF answers in each state of the UE, how it tells that a message was not delivered, and how messages of the UE are subscribed to (29.518 5.2.2.3.1 to 5.2.2.3.4). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## The request -/

/-- The procedures in which N1 or N2 messages about a UE go through the AMF with N1N2MessageTransfer, as `about` names them. -/
def transferProcedures : List String := [
  "network triggered service request", "establishment of a PDU session", "modification of a PDU session", "release of a PDU session", "session and service continuity and management of the user plane path", "N2 handover between NG-RAN nodes", "SMS over NAS",
  "UE assisted and UE based positioning", "network assisted positioning", "LCS event report", "event reporting in RRC inactive state", "LCS cancel location", "LCS periodic-triggered invoke", "delivery of UE policies", "mobile terminated data in the control plane, anchored in the UPF",
  "mobile terminated data, anchored in the NEF", "interworking with the EPC", "establishment of N3 data transfer by the SMF", "W-5GAN: establishment of a PDU session by a 5G-RG", "W-5GAN: modification of a PDU session by a 5G-RG or the network", "W-5GAN: release of a PDU session by a 5G-RG or the network",
  "W-5GAN: establishment of a PDU session for an FN-RG", "W-5GAN: selective deactivation of a user plane connection by the core", "W-5GAN: modification of a PDU session for an FN-RG", "W-5GAN: release of a PDU session for an FN-RG",
  "W-5GAN: establishment of a PDU session for a device without 5G behind a CRG", "W-5GAN: modification of a PDU session for a device without 5G behind a CRG", "W-5GAN: release of a PDU session for a device without 5G behind a CRG", "handover between 3GPP access and W-5GAN", "handover from EPS to W-5GAN",
  "transfer of UAV data in N1 SM", "MBS join and session establishment", "MBS activation", "removal from a multicast session by the network, or release of an MBS session", "procedures of a PRU", "SL-MT-LR with an LMF", "SL-MT-LR for periodic or triggered location events", "5GC-MT-LR with sidelink positioning",
  "user plane connection between UE and LMF", "data collection for NG-RAN models for AI/ML positioning"]

/-- In each of these procedures (`transferProcedures`), a network function that has N1 or N2 information to send to the UE or to the access network has the AMF transfer it with N1N2MessageTransfer. -/
abbrev transfersGoThroughTheAmf : Rule (AmfDeed "transfers go through the amf") where
  sources := [⟨"29.518", "5.2.2.3.1.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.deed == "sends the information with N1N2MessageTransfer" && transferProcedures.contains x.about && x.holds ["it has N1 or N2 information to send to the UE or the access network"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the information with N1N2MessageTransfer", about := "modification of a PDU session", told := [("it has N1 or N2 information to send to the UE or the access network", true)], done := true }
  broken := { nfType := "SMSF", deed := "sends the information with N1N2MessageTransfer", about := "SMS over NAS", told := [("it has N1 or N2 information to send to the UE or the access network", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transfersGoThroughTheAmf.watch : Watch transfersGoThroughTheAmf where read := amfDeeds "transfers go through the amf"

/-- The operations of this rule. -/
def ueMessageRequestsHaveTheirMethodAndUriOperations : List String := ["N1N2MessageTransfer", "N1N2TransferFailureNotification", "N1N2MessageSubscribe", "N1N2MessageUnSubscribe"]
/-- A request on the messages of a UE has the method and the URI of its operation (`commRows`): a POST on the collection of N1 and N2 messages to transfer one; a POST on the collection of subscriptions of the UE, and a DELETE on one of them; and for the failure of a transfer, a POST on the URI that the consumer gave in its request for this transfer. -/
abbrev ueMessageRequestsHaveTheirMethodAndUri : Rule (AmfSent "ue message requests have their method and uri") where
  sources := [⟨"29.518", "5.2.2.3.1.1"⟩, ⟨"29.518", "5.2.2.3.2"⟩, ⟨"29.518", "5.2.2.3.3.1"⟩, ⟨"29.518", "5.2.2.3.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isRequest && x.byNf && x.intent.any ueMessageRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "N1N2MessageTransfer", intent := some "N1N2MessageTransfer" }
  broken := { sent := { procedureAsk "N1N2MessageUnSubscribe" with request := { (procedureAsk "N1N2MessageUnSubscribe").request with method := "HEAD" } }, intent := some "N1N2MessageUnSubscribe" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMessageRequestsHaveTheirMethodAndUri.watch : Watch ueMessageRequestsHaveTheirMethodAndUri where read := amfMessages "ue message requests have their method and uri"

/-- What a transfer may carry. -/
def transferMayCarryItsInformationContents : List ProcedureContent := [
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["pduSessionId"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["lcsCorrelationId"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["n1MessageContainer"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["n2InfoContainer"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["mtData"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["arp"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["ppi"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["5qi"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["n1n2FailureTxfNotifURI"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["lastMsgIndication"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["nfId"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["skipInd"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["areaOfValidity"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["maAcceptedInd"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["extBufSupport"], []⟩,
  ⟨"N1N2MessageTransfer", 0, [[]], [], [], ["targetAccess"], []⟩]
/-- A request to transfer messages may have any of these: the identity of the PDU session or the LCS correlation identity, the N1 message, the N2 information, mobile terminated data, the ARP, the paging policy indication, the 5QI, the URI to be told of a failure, the indication of the last message, the identity of the consumer, the indication to skip the N1 message, the area where the N2 information is valid, the indications of an MA PDU session and of extended buffering, and the access to use. -/
abbrev transferMayCarryItsInformation : Rule (AmfSent "transfer may carry its information") where
  sources := [⟨"29.518", "5.2.2.3.1.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents transferMayCarryItsInformationContents).isEmpty
  demands x := (x.contents transferMayCarryItsInformationContents).any x.contains
  respected := { sent := procedureAsk "N1N2MessageTransfer" "{\"pduSessionId\":{\"x\":1},\"lcsCorrelationId\":{\"x\":1},\"n1MessageContainer\":{\"x\":1},\"n2InfoContainer\":{\"x\":1},\"mtData\":{\"x\":1},\"arp\":{\"x\":1},\"ppi\":{\"x\":1},\"5qi\":{\"x\":1},\"n1n2FailureTxfNotifURI\":{\"x\":1},\"lastMsgIndication\":{\"x\":1},\"nfId\":{\"x\":1},\"skipInd\":{\"x\":1},\"areaOfValidity\":{\"x\":1},\"maAcceptedInd\":{\"x\":1},\"extBufSupport\":{\"x\":1},\"targetAccess\":{\"x\":1}}" }
  broken := { sent := procedureAsk "N1N2MessageTransfer" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferMayCarryItsInformation.watch : Watch transferMayCarryItsInformation where read := amfMessages "transfer may carry its information"

/-- What is out of place in which case. -/
def someTransferInformationHasItsConditionContents : List ProcedureContent := [
  ⟨"N1N2MessageTransfer", 0, [["no MA PDU session is established"]], [], [], ["maAcceptedInd"], ["true"]⟩,
  ⟨"N1N2MessageTransfer", 0, [["the SMF has not found that extended buffering applies"]], [], [], ["extBufSupport"], ["true"]⟩,
  ⟨"N1N2MessageTransfer", 0, [["the PDU session is no MA PDU session", "the request transfers no LPP message", "the PDU session is not handed over between two access types"]], [], [], ["targetAccess"], []⟩]
/-- Some of this information has a condition. Without an MA PDU session that is established there is no indication that it is accepted; without extended buffering that applies, no indication of its support. The access to use is not named for a PDU session with a single access, except for an LPP message and when the SMF releases the resources of the old access in a handover between accesses. -/
abbrev someTransferInformationHasItsCondition : Rule (AmfSent "some transfer information has its condition") where
  sources := [⟨"29.518", "5.2.2.3.1.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents someTransferInformationHasItsConditionContents).isEmpty
  demands x := (x.contents someTransferInformationHasItsConditionContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "N1N2MessageTransfer", told := [("no MA PDU session is established", true)] }
  broken := { sent := procedureAsk "N1N2MessageTransfer" "{\"targetAccess\":{\"x\":1}}", told := [("the PDU session is no MA PDU session", true), ("the request transfers no LPP message", true), ("the PDU session is not handed over between two access types", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someTransferInformationHasItsCondition.watch : Watch someTransferInformationHasItsCondition where read := amfMessages "some transfer information has its condition"

/-- The access to name. -/
def oldAccessIsNamedInAHandoverContents : List ProcedureContent := [
  ⟨"N1N2MessageTransfer", 0, [["the SMF releases the N2 resources of the PDU session in the old access, in a handover between 3GPP and non-3GPP access within the AMF", "the old access is 3GPP access"]], [], [], ["targetAccess"], ["3GPP_ACCESS"]⟩,
  ⟨"N1N2MessageTransfer", 0, [["the SMF releases the N2 resources of the PDU session in the old access, in a handover between 3GPP and non-3GPP access within the AMF", "the old access is non-3GPP access"]], [], [], ["targetAccess"], ["NON_3GPP_ACCESS"]⟩]
/-- In a handover within the AMF between 3GPP and non-3GPP access, the SMF that releases the N2 resources of the old access names this access in `targetAccess`. -/
abbrev oldAccessIsNamedInAHandover : Rule (AmfSent "old access is named in ahandover") where
  sources := [⟨"29.518", "5.2.2.3.1.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && !(x.contents oldAccessIsNamedInAHandoverContents).isEmpty
  demands x := (x.contents oldAccessIsNamedInAHandoverContents).all x.contains
  respected := { sent := procedureAsk "N1N2MessageTransfer" "{\"targetAccess\":\"3GPP_ACCESS\"}", told := [("the SMF releases the N2 resources of the PDU session in the old access, in a handover between 3GPP and non-3GPP access within the AMF", true), ("the old access is 3GPP access", true)] }
  broken := { sent := procedureAsk "N1N2MessageTransfer", told := [("the SMF releases the N2 resources of the PDU session in the old access, in a handover between 3GPP and non-3GPP access within the AMF", true), ("the old access is non-3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldAccessIsNamedInAHandover.watch : Watch oldAccessIsNamedInAHandover where read := amfMessages "old access is named in ahandover"

/-! ## When the request is accepted -/

/-- The code for each state. -/
def acceptedTransferHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"N1N2MessageTransfer", [["the AMF is able to transfer the message to the UE or the access network"], ["the UE is CM-IDLE in non-3GPP access and CM-CONNECTED in 3GPP access", "the PDU session belongs to non-3GPP access", "the SMF sends an N1 SM message without N2 SM information"], ["the request has an area of validity for the N2 SM information", "the UE is CM-CONNECTED", "the UE is outside the area of validity"]], [], [200]⟩,
  ⟨"N1N2MessageTransfer", [["the UE is CM-IDLE", "asynchronous communication is invoked, so that the UE is not paged"], ["the UE is CM-IDLE", "the UE is reachable over 3GPP access", "the AMF pages the UE"], ["the UE is CM-IDLE in non-3GPP access and CM-CONNECTED in 3GPP access", "the AMF starts the NAS Notification procedure"]], [], [202]⟩]
/-- The AMF answers a transfer that it accepts with 200 when it can send the message, also when it sends an N1 SM message for a PDU session of non-3GPP access over 3GPP access, and when it drops N2 SM information because the connected UE is outside the area where it is valid. It answers 202 when asynchronous communication is invoked and the UE is not paged, when it pages an idle UE that is reachable, and when it starts a NAS notification over 3GPP access. -/
abbrev acceptedTransferHasItsCode : Rule (AmfSent "accepted transfer has its code") where
  sources := [⟨"29.518", "5.2.2.3.1.1"⟩, ⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.answers acceptedTransferHasItsCodeCodes).isEmpty
  demands x := (x.answers acceptedTransferHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 200 "{\"cause\":\"N1_N2_TRANSFER_INITIATED\"}", told := [("the AMF is able to transfer the message to the UE or the access network", true)] }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 200 "{\"cause\":\"N1_N2_TRANSFER_INITIATED\"}", told := [("the UE is CM-IDLE", true), ("asynchronous communication is invoked, so that the UE is not paged", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedTransferHasItsCode.watch : Watch acceptedTransferHasItsCode where read := amfMessages "accepted transfer has its code"

/-- The cause for each state. -/
def acceptedTransferSaysItsStateContents : List ProcedureContent := [
  ⟨"N1N2MessageTransfer", 200, [["the AMF is able to transfer the message to the UE or the access network"], ["the UE is CM-IDLE in non-3GPP access and CM-CONNECTED in 3GPP access", "the PDU session belongs to non-3GPP access", "the SMF sends an N1 SM message without N2 SM information"]], [], [], ["cause"], ["N1_N2_TRANSFER_INITIATED"]⟩,
  ⟨"N1N2MessageTransfer", 200, [["the request has an area of validity for the N2 SM information", "the UE is CM-CONNECTED", "the UE is outside the area of validity"]], [], [], ["cause"], ["N2_MSG_NOT_TRANSFERRED"]⟩,
  ⟨"N1N2MessageTransfer", 202, [["the UE is CM-IDLE", "asynchronous communication is invoked, so that the UE is not paged"]], [], [], ["cause"], ["WAITING_FOR_ASYNCHRONOUS_TRANSFER"]⟩,
  ⟨"N1N2MessageTransfer", 202, [["the UE is CM-IDLE", "the UE is reachable over 3GPP access", "the AMF pages the UE"], ["the UE is CM-IDLE in non-3GPP access and CM-CONNECTED in 3GPP access", "the AMF starts the NAS Notification procedure"]], [], [], ["cause"], ["ATTEMPTING_TO_REACH_UE"]⟩]
/-- The answer says in `cause` what became of the message: `N1_N2_TRANSFER_INITIATED` when its transfer has begun, `N2_MSG_NOT_TRANSFERRED` outside the area of validity, `WAITING_FOR_ASYNCHRONOUS_TRANSFER` with asynchronous communication, `ATTEMPTING_TO_REACH_UE` when the UE is paged or notified. -/
abbrev acceptedTransferSaysItsState : Rule (AmfSent "accepted transfer says its state") where
  sources := [⟨"29.518", "5.2.2.3.1.1"⟩, ⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents acceptedTransferSaysItsStateContents).isEmpty
  demands x := (x.contents acceptedTransferSaysItsStateContents).all x.contains
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 200 "{\"cause\":\"N1_N2_TRANSFER_INITIATED\"}", told := [("the AMF is able to transfer the message to the UE or the access network", true)] }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 202, told := [("the UE is CM-IDLE", true), ("the UE is reachable over 3GPP access", true), ("the AMF pages the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedTransferSaysItsState.watch : Watch acceptedTransferSaysItsState where read := amfMessages "accepted transfer says its state"

/-- Where the URI stands. -/
def storedTransferHasItsUriContents : List ProcedureContent := [
  ⟨"N1N2MessageTransfer", 202, [[]], [], [], ["(header)", "location"], []⟩]
/-- An answer 202 has in its Location header the URI of the resource that the AMF has for the message. -/
abbrev storedTransferHasItsUri : Rule (AmfSent "stored transfer has its uri") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents storedTransferHasItsUriContents).isEmpty
  demands x := (x.contents storedTransferHasItsUriContents).all x.contains
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 202 "{\"cause\":\"ATTEMPTING_TO_REACH_UE\"}" (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedTransferHasItsUri.watch : Watch storedTransferHasItsUri where read := amfMessages "stored transfer has its uri"

/-- For a UE that is idle, and whose message is to be skipped in this case (`skipInd` true in the request), the AMF should answer 200 with the cause `N1_MSG_NOT_TRANSFERRED`. -/
abbrev skippedMessageShouldBeTold : Rule (AmfSent "skipped message should be told") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.byAmf && x.holds [["the UE is CM-IDLE in 3GPP access", "the message belongs to 3GPP access"], ["the UE is CM-IDLE in 3GPP access and in non-3GPP access", "the message belongs to non-3GPP access"]] && !(300 ≤ x.status && x.status < 400) && !x.isRequest && x.asked (["skipInd"], "true") && x.procedureIn ["N1N2MessageTransfer"]
  demands x := x.status == 200 && x.shows (["cause"], "N1_MSG_NOT_TRANSFERRED")
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 200 "{\"cause\":\"N1_MSG_NOT_TRANSFERRED\"}" (asked := "{\"skipInd\":true}"), told := [("the UE is CM-IDLE in 3GPP access", true), ("the message belongs to 3GPP access", true)] }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 202 "{\"cause\":\"ATTEMPTING_TO_REACH_UE\"}" (asked := "{\"skipInd\":true}"), told := [("the UE is CM-IDLE in 3GPP access", true), ("the message belongs to 3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def skippedMessageShouldBeTold.watch : Watch skippedMessageShouldBeTold where read := amfMessages "skipped message should be told"

/-- What follows from each state. -/
def storedMessageIsSentLaterCases : List CommonDuty := [
  ⟨"updates the UE context and stores the N1 and N2 information", [["the AMF answered with the cause WAITING_FOR_ASYNCHRONOUS_TRANSFER"]]⟩,
  ⟨"sends the stored information to the UE or the access network", [["the AMF answered with the cause WAITING_FOR_ASYNCHRONOUS_TRANSFER", "the UE has become reachable"], ["the AMF answered with the cause ATTEMPTING_TO_REACH_UE", "the stored information belongs to 3GPP access", "the UE responded with a service request"]]⟩,
  ⟨"stores the N1 and N2 information", [["the AMF answered with the cause ATTEMPTING_TO_REACH_UE", "the information belongs to 3GPP access"]]⟩,
  ⟨"stores the N1 SM information", [["the AMF answered with the cause ATTEMPTING_TO_REACH_UE", "the information belongs to non-3GPP access", "no N2 information was received", "the AMF started to page the UE"]]⟩,
  ⟨"sends the stored N1 SM information over 3GPP access", [["the AMF stored N1 SM information for non-3GPP access that came without N2 information", "the UE responded with a service request"]]⟩,
  ⟨"sends the N1 SM message over 3GPP access", [["the UE is CM-IDLE in non-3GPP access and CM-CONNECTED in 3GPP access", "the PDU session belongs to non-3GPP access", "the SMF sends an N1 SM message without N2 SM information"]]⟩,
  ⟨"tells the SMF that the access type of the PDU session can change from non-3GPP to 3GPP access", [["the AMF answered with the cause ATTEMPTING_TO_REACH_UE", "the UE responded with a list of allowed PDU sessions", "the PDU session of non-3GPP access is in this list"]]⟩]
/-- What the AMF does with a message that it could not send at once. With asynchronous communication it updates the context of the UE, stores the message, and sends it when the UE becomes reachable. When it pages or notifies the UE, it stores what belongs to 3GPP access and sends it once the UE answers with a service request; it stores an N1 SM message for non-3GPP access that came without N2 information, and then sends it over 3GPP access. An N1 SM message alone for an idle non-3GPP access goes over the connected 3GPP access. For a PDU session of non-3GPP access that the UE has in its list of allowed PDU sessions, it tells the SMF that the access can change to 3GPP (29.502 5.2.2.3.2.1). -/
abbrev storedMessageIsSentLater : Rule (AmfDeed "stored message is sent later") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue storedMessageIsSentLaterCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "updates the UE context and stores the N1 and N2 information", told := [("the AMF answered with the cause WAITING_FOR_ASYNCHRONOUS_TRANSFER", true)], done := true }
  broken := { nfType := "AMF", deed := "tells the SMF that the access type of the PDU session can change from non-3GPP to 3GPP access", told := [("the AMF answered with the cause ATTEMPTING_TO_REACH_UE", true), ("the UE responded with a list of allowed PDU sessions", true), ("the PDU session of non-3GPP access is in this list", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedMessageIsSentLater.watch : Watch storedMessageIsSentLater where read := amfDeeds "stored message is sent later"

/-- When it notifies. -/
def undeliveredMessageIsToldToItsSenderCases : List CommonDuty := [
  ⟨"notifies the network function that asked for the transfer", [["the AMF answered with the cause ATTEMPTING_TO_REACH_UE", "the request had a notification URI", "the paging or the NAS notification has failed"], ["the AMF answered with the cause ATTEMPTING_TO_REACH_UE", "the request had a notification URI", "the UE responded with a list of allowed PDU sessions", "the PDU session of non-3GPP access is not in this list"]]⟩]
/-- After it answered that it tries to reach the UE, the AMF notifies the network function (5.2.2.3.2), if this one gave a URI for it, when the paging or the NAS notification has failed, and when the list of allowed PDU sessions of the UE does not have the PDU session of non-3GPP access. -/
abbrev undeliveredMessageIsToldToItsSender : Rule (AmfDeed "undelivered message is told to its sender") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue undeliveredMessageIsToldToItsSenderCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the network function that asked for the transfer", told := [("the AMF answered with the cause ATTEMPTING_TO_REACH_UE", true), ("the request had a notification URI", true), ("the paging or the NAS notification has failed", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the network function that asked for the transfer", told := [("the AMF answered with the cause ATTEMPTING_TO_REACH_UE", true), ("the request had a notification URI", true), ("the paging or the NAS notification has failed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def undeliveredMessageIsToldToItsSender.watch : Watch undeliveredMessageIsToldToItsSender where read := amfDeeds "undelivered message is told to its sender"

/-! ## What the consumer makes of the answer -/

/-- What the consumer leaves. -/
def storedMessageUriIsOnlyAMarkCases : List CommonDuty := [
  ⟨"sends a service request to the URI in the Location header", [["it received an answer 202 to N1N2MessageTransfer"]]⟩,
  ⟨"uses the URI for something else than to match a failure notification with its transfer", [["it received an answer 202 to N1N2MessageTransfer"]]⟩]
/-- The consumer sends no service request to the URI in the Location header of the answer, and uses it only to match a later failure notification with the transfer. -/
abbrev storedMessageUriIsOnlyAMark : Rule (AmfDeed "stored message uri is only amark") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue storedMessageUriIsOnlyAMarkCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "sends a service request to the URI in the Location header", told := [("it received an answer 202 to N1N2MessageTransfer", true)], done := false }
  broken := { nfType := "SMF", deed := "uses the URI for something else than to match a failure notification with its transfer", told := [("it received an answer 202 to N1N2MessageTransfer", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedMessageUriIsOnlyAMark.watch : Watch storedMessageUriIsOnlyAMark where read := amfDeeds "stored message uri is only amark"

/-- When it waits. -/
def consumerWaitsWhileTheUeIsSoughtCases : List CommonDuty := [
  ⟨"sends further signalling for the UE", [["it received the cause ATTEMPTING_TO_REACH_UE", "the signalling has no higher priority"]]⟩]
/-- A consumer that received the cause `ATTEMPTING_TO_REACH_UE` sends no further signalling for the UE, unless this signalling has a higher priority. -/
abbrev consumerWaitsWhileTheUeIsSought : Rule (AmfDeed "consumer waits while the ue is sought") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue consumerWaitsWhileTheUeIsSoughtCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "sends further signalling for the UE", told := [("it received the cause ATTEMPTING_TO_REACH_UE", true), ("the signalling has no higher priority", true)], done := false }
  broken := { nfType := "SMF", deed := "sends further signalling for the UE", told := [("it received the cause ATTEMPTING_TO_REACH_UE", true), ("the signalling has no higher priority", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerWaitsWhileTheUeIsSought.watch : Watch consumerWaitsWhileTheUeIsSought where read := amfDeeds "consumer waits while the ue is sought"

/-! ## When the request is refused -/

/-- The reasons to refuse. -/
def refusedTransferHasItsReasonCases : List ProcedureRefusal := [
  ⟨"N1N2MessageTransfer", [["a paging with a higher or the same priority is going on", "the UE is in 3GPP access"]], [], 409, "HIGHER_PRIORITY_REQUEST_ONGOING"⟩,
  ⟨"N1N2MessageTransfer", [["a registration procedure is going on"]], [], 409, "TEMPORARY_REJECT_REGISTRATION_ONGOING"⟩,
  ⟨"N1N2MessageTransfer", [["an Xn handover, an N2 handover or a handover to EPS is going on", "the AMF rejects the request for this reason"]], [], 409, "TEMPORARY_REJECT_HANDOVER_ONGOING"⟩,
  ⟨"N1N2MessageTransfer", [["a service request is going on for the PDU session", "the request has a PDU Session Resource Setup Request Transfer for it", "the AMF rejects the request for this reason"]], [], 409, "TEMPORARY_REJECT_SR_ONGOING"⟩,
  ⟨"N1N2MessageTransfer", [["the request transfers a PDU Session Resource Modify Request or a PDU Session Resource Release Command", "the UE is CM-IDLE for the access type of the PDU session"]], [], 409, "UE_IN_CM_IDLE_STATE"⟩,
  ⟨"N1N2MessageTransfer", [["the RAT type is NB-IoT", "two PDU sessions of the UE have active user plane resources already"]], [], 409, "MAX_ACTIVE_SESSIONS_EXCEEDED"⟩,
  ⟨"N1N2MessageTransfer", [["the paging restrictions of the UE keep the request from causing a paging"]], [], 409, "REJECTION_DUE_TO_PAGING_RESTRICTION"⟩,
  ⟨"N1N2MessageTransfer", [["the request transfers an N1 message of the class UPP-CM", "the UE does not support several LCS user plane connections", "the UE has such a connection with another LMF", "the request does not come from the target LMF of a modification of this connection"]], [], 409, "MAX_LCS_UPP_CONN_REACHED"⟩,
  ⟨"N1N2MessageTransfer", [["the UE is in a non-allowed area", "the service is not a regulatory prioritized service"]], [], 403, "UE_IN_NON_ALLOWED_AREA"⟩,
  ⟨"N1N2MessageTransfer", [["the request transfers an N1 LPP message", "the UE does not support LPP in N1 mode"]], [], 403, "UE_WITHOUT_N1_LPP_SUPPORT"⟩,
  ⟨"N1N2MessageTransfer", [["nfId names another SMF than the one stored for the PDU session", "the SM context is not being relocated"]], [], 403, "INVALID_SM_CONTEXT"⟩,
  ⟨"N1N2MessageTransfer", [["the UE is not a valid PRU"]], [(["pruInd"], "true")], 403, "INVALID_PRU"⟩,
  ⟨"N1N2MessageTransfer", [["the UE is currently unreachable"]], [], 504, "UE_NOT_REACHABLE"⟩,
  ⟨"N1N2MessageTransfer", [["the UE does not respond for the moment", "the AMF rejects the request for this reason"]], [], 504, "UE_NOT_RESPONDING"⟩]
/-- In each of these cases the AMF refuses the transfer with the code and the application error of the case. 409: a paging with a higher or the same priority is going on; a registration is; the AMF rejects because of a handover or, for the setup of the resources of the same PDU session, because of a service request; the request modifies or releases N2 resources while the UE is idle for the access; an NB-IoT UE has two active PDU sessions already; paging restrictions stand against it; a UE with a single LCS user plane connection has it with another LMF. 403: the UE is in a non-allowed area and the service is not a regulatory prioritized one; the UE does not support LPP in N1 mode; the request names another SMF than the stored one, while the SM context is not being relocated; the UE is no valid PRU. 504: the UE cannot be reached now; it does not respond for the moment, and the AMF rejects for this. -/
abbrev refusedTransferHasItsReason : Rule (AmfSent "refused transfer has its reason") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.refusals refusedTransferHasItsReasonCases).isEmpty
  demands x := (x.refusals refusedTransferHasItsReasonCases).any x.refusesAs
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 409 "{\"error\":{\"cause\":\"HIGHER_PRIORITY_REQUEST_ONGOING\"}}", told := [("a paging with a higher or the same priority is going on", true), ("the UE is in 3GPP access", true)] }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 400, told := [("the UE does not respond for the moment", true), ("the AMF rejects the request for this reason", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedTransferHasItsReason.watch : Watch refusedTransferHasItsReason where read := amfMessages "refused transfer has its reason"

/-- The cases left open. -/
def someRefusalsAreLeftToTheAmfCases : List CommonDuty := [
  ⟨"rejects the request to transfer messages", [["a service request is going on for the PDU session", "the request has a PDU Session Resource Setup Request Transfer for it"], ["the UE does not respond for the moment"]]⟩]
/-- The AMF may refuse a transfer with the setup of the resources of a PDU session because a service request is going on for the same PDU session, and it may refuse a transfer because the UE does not respond for the moment. -/
abbrev someRefusalsAreLeftToTheAmf : Rule (AmfDeed "some refusals are left to the amf") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue someRefusalsAreLeftToTheAmfCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "rejects the request to transfer messages", told := [("a service request is going on for the PDU session", true), ("the request has a PDU Session Resource Setup Request Transfer for it", true)], done := true }
  broken := { nfType := "AMF", deed := "rejects the request to transfer messages", told := [("a service request is going on for the PDU session", true), ("the request has a PDU Session Resource Setup Request Transfer for it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someRefusalsAreLeftToTheAmf.watch : Watch someRefusalsAreLeftToTheAmf where read := amfDeeds "some refusals are left to the amf"

/-- The two SMFs. -/
def bothSmfsAreServedInARelocationCases : List CommonDuty := [
  ⟨"allows N1N2MessageTransfer of this SMF", [["the SM context is being relocated", "the SMF holds the old SM context"], ["the SM context is being relocated", "the SMF holds the new SM context"]]⟩]
/-- While the SM context of a PDU session is being relocated, such as when an I-SMF is inserted, changed or removed, the AMF accepts transfers from the SMF with the old SM context and from the one with the new one. -/
abbrev bothSmfsAreServedInARelocation : Rule (AmfDeed "both smfs are served in arelocation") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue bothSmfsAreServedInARelocationCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "allows N1N2MessageTransfer of this SMF", told := [("the SM context is being relocated", true), ("the SMF holds the old SM context", true)], done := true }
  broken := { nfType := "AMF", deed := "allows N1N2MessageTransfer of this SMF", told := [("the SM context is being relocated", true), ("the SMF holds the old SM context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothSmfsAreServedInARelocation.watch : Watch bothSmfsAreServedInARelocation where read := amfDeeds "both smfs are served in arelocation"

/-- The codes and the application errors of a transfer, from the table of 6.1.3.5.3.1. -/
def transferFailures : List ProcedureFailure := [
  commFailureRow .transferMessage "error or the body"]
/-- A transfer that fails or is redirected is answered with a code that the table of the operation lists (`transferFailures`), or with an error code that 29.500 makes mandatory for a POST. -/
abbrev failedTransferHasAListedCode : Rule (AmfSent "failed transfer has alisted code") where
  sources := [⟨"29.518", "5.2.2.3.1.1"⟩, ⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures transferFailures).isEmpty
  demands x := (x.failures transferFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 409 "{\"error\":{\"cause\":\"UE_IN_CM_IDLE_STATE\"}}" }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedTransferHasAListedCode.watch : Watch failedTransferHasAListedCode where read := amfMessages "failed transfer has alisted code"

/-- An answer 4xx or 5xx to a transfer has problem details; for a code with application errors in the table, their cause is one of these, or one that 29.500 has for the code. They stand in `error` of an N1N2MessageTransferError; where the table of the operation has problem details alone, as for 403 and 404, they may also be the body. -/
abbrev failedTransferIsExplained : Rule (AmfSent "failed transfer is explained") where
  sources := [⟨"29.518", "5.2.2.3.1.1"⟩, ⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && !(x.failures transferFailures).isEmpty
  demands x := (x.failures transferFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 409 "{\"error\":{\"cause\":\"UE_IN_CM_IDLE_STATE\"}}" }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedTransferIsExplained.watch : Watch failedTransferIsExplained where read := amfMessages "failed transfer is explained"

/-- What a refusal may add. -/
def refusalMayTellWhenToRetryContents : List ProcedureContent := [
  ⟨"N1N2MessageTransfer", 409, [[]], [(["error", "cause"], "HIGHER_PRIORITY_REQUEST_ONGOING")], [], ["errInfo", "retryAfter"], []⟩,
  ⟨"N1N2MessageTransfer", 409, [[]], [(["error", "cause"], "HIGHER_PRIORITY_REQUEST_ONGOING")], [], ["errInfo", "highestPrioArp"], []⟩,
  ⟨"N1N2MessageTransfer", 409, [[]], [(["error", "cause"], "TEMPORARY_REJECT_REGISTRATION_ONGOING")], [], ["errInfo", "retryAfter"], []⟩,
  ⟨"N1N2MessageTransfer", 504, [[]], [(["error", "cause"], "UE_NOT_RESPONDING")], [], ["errInfo", "retryAfter"], []⟩]
/-- The AMF may say after how long to try again (`retryAfter`) when it refuses a transfer because of a paging with a higher or the same priority, because of a registration, or because the UE does not respond. In the first case it may also give the ARP of the QoS flow for which it pages. -/
abbrev refusalMayTellWhenToRetry : Rule (AmfSent "refusal may tell when to retry") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents refusalMayTellWhenToRetryContents).isEmpty
  demands x := (x.contents refusalMayTellWhenToRetryContents).any x.contains
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 409 "{\"error\":{\"cause\":\"HIGHER_PRIORITY_REQUEST_ONGOING\"},\"errInfo\":{\"retryAfter\":{\"x\":1},\"highestPrioArp\":{\"x\":1}}}" }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 504 "{\"error\":{\"cause\":\"UE_NOT_RESPONDING\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalMayTellWhenToRetry.watch : Watch refusalMayTellWhenToRetry where read := amfMessages "refusal may tell when to retry"

/-- Where the time stands. -/
def bufferedTransferIsToldItsWaitContents : List ProcedureContent := [
  ⟨"N1N2MessageTransfer", 504, [["the UE is in MICO mode"], ["the UE uses extended idle mode DRX"]], [(["error", "cause"], "UE_NOT_REACHABLE")], [(["extBufSupport"], "true")], ["errInfo", "maxWaitingTime"], []⟩]
/-- When the request supports extended buffering (`extBufSupport` true) and is refused because the UE is in MICO mode or uses extended idle mode DRX, the answer has the estimated maximum waiting time. -/
abbrev bufferedTransferIsToldItsWait : Rule (AmfSent "buffered transfer is told its wait") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents bufferedTransferIsToldItsWaitContents).isEmpty
  demands x := (x.contents bufferedTransferIsToldItsWaitContents).all x.contains
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 504 "{\"error\":{\"cause\":\"UE_NOT_REACHABLE\"},\"errInfo\":{\"maxWaitingTime\":{\"x\":1}}}" (asked := "{\"extBufSupport\":true}"), told := [("the UE is in MICO mode", true)] }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 504 "{\"error\":{\"cause\":\"UE_NOT_REACHABLE\"}}" (asked := "{\"extBufSupport\":true}"), told := [("the UE is in MICO mode", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferedTransferIsToldItsWait.watch : Watch bufferedTransferIsToldItsWait where read := amfMessages "buffered transfer is told its wait"

/-- When it pages. -/
def sleepingUeIsPagedWhenItWakesCases : List CommonDuty := [
  ⟨"pages the UE", [["it answered a transfer for the UE with 504", "the UE uses extended idle mode DRX", "it finds that the UE is reachable"]]⟩]
/-- After it answered 504 for a UE with extended idle mode DRX, the AMF pages this UE when it finds it reachable. -/
abbrev sleepingUeIsPagedWhenItWakes : Rule (AmfDeed "sleeping ue is paged when it wakes") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue sleepingUeIsPagedWhenItWakesCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "pages the UE", told := [("it answered a transfer for the UE with 504", true), ("the UE uses extended idle mode DRX", true), ("it finds that the UE is reachable", true)], done := true }
  broken := { nfType := "AMF", deed := "pages the UE", told := [("it answered a transfer for the UE with 504", true), ("the UE uses extended idle mode DRX", true), ("it finds that the UE is reachable", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sleepingUeIsPagedWhenItWakes.watch : Watch sleepingUeIsPagedWhenItWakes where read := amfDeeds "sleeping ue is paged when it wakes"

/-- When it waits. -/
def pagingIsNotDisturbedCases : List CommonDuty := [
  ⟨"initiates downlink messaging", [["it received the error HIGHER_PRIORITY_REQUEST_ONGOING", "the retryAfter time that the AMF gave has not expired"]]⟩]
/-- When the AMF refused because of a paging with a higher or the same priority and said when to try again, the consumer starts no downlink messaging before this time is over. -/
abbrev pagingIsNotDisturbed : Rule (AmfDeed "paging is not disturbed") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue pagingIsNotDisturbedCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "initiates downlink messaging", told := [("it received the error HIGHER_PRIORITY_REQUEST_ONGOING", true), ("the retryAfter time that the AMF gave has not expired", true)], done := false }
  broken := { nfType := "SMF", deed := "initiates downlink messaging", told := [("it received the error HIGHER_PRIORITY_REQUEST_ONGOING", true), ("the retryAfter time that the AMF gave has not expired", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingIsNotDisturbed.watch : Watch pagingIsNotDisturbed where read := amfDeeds "paging is not disturbed"

/-- When it should wait. -/
def refusedConsumerShouldWaitCases : List CommonDuty := [
  ⟨"initiates a new N1N2MessageTransfer request", [["it received the error TEMPORARY_REJECT_REGISTRATION_ONGOING", "the retryAfter time that the AMF gave has not expired"], ["it received the error UE_NOT_RESPONDING", "the retryAfter time that the AMF gave has not expired"]]⟩]
/-- When the AMF refused because of a registration, or because the UE does not respond, and said when to try again, the consumer should start no new transfer before this time is over. -/
abbrev refusedConsumerShouldWait : Rule (AmfDeed "refused consumer should wait") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue refusedConsumerShouldWaitCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "initiates a new N1N2MessageTransfer request", told := [("it received the error TEMPORARY_REJECT_REGISTRATION_ONGOING", true), ("the retryAfter time that the AMF gave has not expired", true)], done := false }
  broken := { nfType := "SMF", deed := "initiates a new N1N2MessageTransfer request", told := [("it received the error TEMPORARY_REJECT_REGISTRATION_ONGOING", true), ("the retryAfter time that the AMF gave has not expired", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedConsumerShouldWait.watch : Watch refusedConsumerShouldWait where read := amfDeeds "refused consumer should wait"

/-- What may stop. -/
def messagesToANonAllowedAreaMayStopCases : List CommonDuty := [
  ⟨"suppresses further messages to the AMF", [["it received the error UE_IN_NON_ALLOWED_AREA", "the messages are not for a regulatory prioritized service"]]⟩]
/-- An SMF that learns that the UE is in a non-allowed area may hold back further messages to the AMF for services that are not regulatory prioritized ones. -/
abbrev messagesToANonAllowedAreaMayStop : Rule (AmfDeed "messages to anon allowed area may stop") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf && ["SMF"].contains x.nfType && x.isDue messagesToANonAllowedAreaMayStopCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "suppresses further messages to the AMF", told := [("it received the error UE_IN_NON_ALLOWED_AREA", true), ("the messages are not for a regulatory prioritized service", true)], done := true }
  broken := { nfType := "SMF", deed := "suppresses further messages to the AMF", told := [("it received the error UE_IN_NON_ALLOWED_AREA", true), ("the messages are not for a regulatory prioritized service", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesToANonAllowedAreaMayStop.watch : Watch messagesToANonAllowedAreaMayStop where read := amfDeeds "messages to anon allowed area may stop"

/-- When it subscribes. -/
def smfShouldLearnWhenTheUeIsBackCases : List CommonDuty := [
  ⟨"subscribes to the Reachability-Report event for UE Reachability Status Change", [["it received the error UE_IN_NON_ALLOWED_AREA", "it suppresses further messages for the UE"]]⟩]
/-- An SMF that holds back these messages should subscribe at the AMF to the event Reachability-Report for the change of the reachability status of the UE. -/
abbrev smfShouldLearnWhenTheUeIsBack : Rule (AmfDeed "smf should learn when the ue is back") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf && ["SMF"].contains x.nfType && x.isDue smfShouldLearnWhenTheUeIsBackCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "subscribes to the Reachability-Report event for UE Reachability Status Change", told := [("it received the error UE_IN_NON_ALLOWED_AREA", true), ("it suppresses further messages for the UE", true)], done := true }
  broken := { nfType := "SMF", deed := "subscribes to the Reachability-Report event for UE Reachability Status Change", told := [("it received the error UE_IN_NON_ALLOWED_AREA", true), ("it suppresses further messages for the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfShouldLearnWhenTheUeIsBack.watch : Watch smfShouldLearnWhenTheUeIsBack where read := amfDeeds "smf should learn when the ue is back"

/-- What the SMF removes. -/
def invalidSmContextIsRemovedCases : List CommonDuty := [
  ⟨"removes the SM context of the PDU session", [["it received the error INVALID_SM_CONTEXT"]]⟩,
  ⟨"releases the PDU session resource in the SMF or the H-SMF", [["it received the error INVALID_SM_CONTEXT", "this resource is available"]]⟩]
/-- An SMF that learns that its SM context is not valid removes it, and releases the resources of the PDU session in the SMF or the H-SMF if there are any. -/
abbrev invalidSmContextIsRemoved : Rule (AmfDeed "invalid sm context is removed") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && ["SMF"].contains x.nfType && x.isDue invalidSmContextIsRemovedCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "removes the SM context of the PDU session", told := [("it received the error INVALID_SM_CONTEXT", true)], done := true }
  broken := { nfType := "SMF", deed := "releases the PDU session resource in the SMF or the H-SMF", told := [("it received the error INVALID_SM_CONTEXT", true), ("this resource is available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidSmContextIsRemoved.watch : Watch invalidSmContextIsRemoved where read := amfDeeds "invalid sm context is removed"

/-- What the SMF does not send. -/
def invalidSmContextEndsInSilenceCases : List CommonDuty := [
  ⟨"sends an SMContextStatusNotification to the AMF for the release of the PDU session", [["it received the error INVALID_SM_CONTEXT"]]⟩]
/-- This SMF does not send the AMF an SMContextStatusNotification for the release of the PDU session. -/
abbrev invalidSmContextEndsInSilence : Rule (AmfDeed "invalid sm context ends in silence") where
  sources := [⟨"29.518", "5.2.2.3.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && ["SMF"].contains x.nfType && x.isDue invalidSmContextEndsInSilenceCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "sends an SMContextStatusNotification to the AMF for the release of the PDU session", told := [("it received the error INVALID_SM_CONTEXT", true)], done := false }
  broken := { nfType := "SMF", deed := "sends an SMContextStatusNotification to the AMF for the release of the PDU session", told := [("it received the error INVALID_SM_CONTEXT", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidSmContextEndsInSilence.watch : Watch invalidSmContextEndsInSilence where read := amfDeeds "invalid sm context ends in silence"

/-! ## The notification of a failure -/

/-- The occasions. -/
def failedDeliveryIsNotifiedCases : List CommonDuty := [
  ⟨"sends the N1N2TransferFailureNotification", [["the consumer gave a notification URI in its request", "the paging or the NAS notification has failed"], ["the consumer gave a notification URI in its request", "the PDU session of non-3GPP access is not allowed to move to 3GPP access"], ["the consumer gave a notification URI in its request", "the UE has rejected the page"], ["the consumer gave a notification URI in its request", "the delivery of the N1 message has failed"]]⟩]
/-- The AMF sends a notification to the URI that the consumer gave in its request when it finds that the paging or the NAS notification failed, that the PDU session of non-3GPP access may not move to 3GPP access, that the UE rejected the page, or that the N1 message was not delivered, such as when the paging by the NG-RAN failed or a handover begins there. -/
abbrev failedDeliveryIsNotified : Rule (AmfDeed "failed delivery is notified") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue failedDeliveryIsNotifiedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the N1N2TransferFailureNotification", told := [("the consumer gave a notification URI in its request", true), ("the paging or the NAS notification has failed", true)], done := true }
  broken := { nfType := "AMF", deed := "sends the N1N2TransferFailureNotification", told := [("the consumer gave a notification URI in its request", true), ("the paging or the NAS notification has failed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDeliveryIsNotified.watch : Watch failedDeliveryIsNotified where read := amfDeeds "failed delivery is notified"

/-- What it has. -/
def failureNoticeHasItsCauseContents : List ProcedureContent := [
  ⟨"N1N2TransferFailureNotification", 0, [[]], [], [], ["cause"], []⟩]
/-- The notification has the cause of the failure, with a value of 6.1.5.6.3.1. -/
abbrev failureNoticeHasItsCause : Rule (AmfSent "failure notice has its cause") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents failureNoticeHasItsCauseContents).isEmpty
  demands x := (x.contents failureNoticeHasItsCauseContents).all x.contains
  respected := { sent := procedureAsk "N1N2TransferFailureNotification" "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\"}" }
  broken := { sent := procedureAsk "N1N2TransferFailureNotification" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureNoticeHasItsCause.watch : Watch failureNoticeHasItsCause where read := amfMessages "failure notice has its cause"

/-- The notification has in `n1n2MsgDataUri` the URI that the AMF gave in the Location header of its answer to the transfer, if it gave one, and otherwise a dummy URI, which is a scheme and a colon alone. -/
abbrev failureNoticeNamesItsTransfer : Rule (AmfSent "failure notice names its transfer") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.follows.isSome && x.procedureIn ["N1N2TransferFailureNotification"]
  demands x := (textAt x.json "n1n2MsgDataUri").any fun u => if ((x.follows.bind (·.response)).bind fun r => headerIn r.headers "location").isSome then (x.follows.bind (·.response)).bind (fun r => headerIn r.headers "location") == some u else isDummyUri u
  respected := { sent := procedureAsk "N1N2TransferFailureNotification" "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http://amf1.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001/n1-n2-messages/m7\"}", follows := some (commTurn .transferMessage "{}" 202 "{}" [("location", "http://amf1.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001/n1-n2-messages/m7")]) }
  broken := { sent := procedureAsk "N1N2TransferFailureNotification" "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\"}", follows := some (commTurn .transferMessage "{}" 202 "{}" [("location", "http://amf1.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001/n1-n2-messages/m7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureNoticeNamesItsTransfer.watch : Watch failureNoticeNamesItsTransfer where read := amfMessages "failure notice names its transfer"

/-- What it may add. -/
def failureNoticeMayAddTimesContents : List ProcedureContent := [
  ⟨"N1N2TransferFailureNotification", 0, [[]], [], [], ["retryAfter"], []⟩,
  ⟨"N1N2TransferFailureNotification", 0, [["the AMF paged the UE, and the paging failed", "extBufSupport was true in the request"]], [], [], ["maxWaitingTime"], []⟩]
/-- The notification may have `retryAfter`, which slows down further transfers. It may have the maximum waiting time when the AMF paged the UE in vain and the request had `extBufSupport` with the value true. -/
abbrev failureNoticeMayAddTimes : Rule (AmfSent "failure notice may add times") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents failureNoticeMayAddTimesContents).isEmpty
  demands x := (x.contents failureNoticeMayAddTimesContents).any x.contains
  respected := { sent := procedureAsk "N1N2TransferFailureNotification" "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\",\"retryAfter\":{\"x\":1}}" }
  broken := { sent := procedureAsk "N1N2TransferFailureNotification", told := [("the AMF paged the UE, and the paging failed", true), ("extBufSupport was true in the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureNoticeMayAddTimes.watch : Watch failureNoticeMayAddTimes where read := amfMessages "failure notice may add times"

/-- When it has none. -/
def waitingTimeNeedsExtendedBufferingContents : List ProcedureContent := [
  ⟨"N1N2TransferFailureNotification", 0, [["the AMF has not tried to page the UE"], ["the paging of the UE has not failed"], ["extBufSupport was not true in the request"]], [], [], ["maxWaitingTime"], []⟩]
/-- The notification has no maximum waiting time when the AMF did not page the UE, when the paging did not fail, or when the request did not have `extBufSupport` with the value true. -/
abbrev waitingTimeNeedsExtendedBuffering : Rule (AmfSent "waiting time needs extended buffering") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents waitingTimeNeedsExtendedBufferingContents).isEmpty
  demands x := (x.contents waitingTimeNeedsExtendedBufferingContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "N1N2TransferFailureNotification" "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\"}", told := [("the AMF has not tried to page the UE", true)] }
  broken := { sent := procedureAsk "N1N2TransferFailureNotification" "{\"maxWaitingTime\":{\"x\":1}}", told := [("the AMF has not tried to page the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitingTimeNeedsExtendedBuffering.watch : Watch waitingTimeNeedsExtendedBuffering where read := amfMessages "waiting time needs extended buffering"

/-- What is deleted. -/
def notifiedConsumerForgetsTheUriCases : List CommonDuty := [
  ⟨"deletes the stored representation of the URI of the N1N2MessageTransfer request", [["it received the N1N2TransferFailureNotification"]]⟩]
/-- A consumer that receives this notification deletes what it stored of the URI of the transfer. -/
abbrev notifiedConsumerForgetsTheUri : Rule (AmfDeed "notified consumer forgets the uri") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue notifiedConsumerForgetsTheUriCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "deletes the stored representation of the URI of the N1N2MessageTransfer request", told := [("it received the N1N2TransferFailureNotification", true)], done := true }
  broken := { nfType := "SMF", deed := "deletes the stored representation of the URI of the N1N2MessageTransfer request", told := [("it received the N1N2TransferFailureNotification", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiedConsumerForgetsTheUri.watch : Watch notifiedConsumerForgetsTheUri where read := amfDeeds "notified consumer forgets the uri"

/-! ## Subscriptions -/

/-- When the PCF subscribes. -/
def pcfSubscribesToUePolicyMessagesCases : List CommonDuty := [
  ⟨"subscribes to the N1 messages of the class UPDP", [["the PCF is to receive the N1 messages of the UE that belong to its UE policy"]]⟩]
/-- A PCF subscribes at the AMF to the N1 messages of the class UPDP to receive those of the UE about its policies. -/
abbrev pcfSubscribesToUePolicyMessages : Rule (AmfDeed "pcf subscribes to ue policy messages") where
  sources := [⟨"29.518", "5.2.2.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && ["PCF"].contains x.nfType && x.isDue pcfSubscribesToUePolicyMessagesCases
  demands x := x.done
  respected := { nfType := "PCF", deed := "subscribes to the N1 messages of the class UPDP", told := [("the PCF is to receive the N1 messages of the UE that belong to its UE policy", true)], done := true }
  broken := { nfType := "PCF", deed := "subscribes to the N1 messages of the class UPDP", told := [("the PCF is to receive the N1 messages of the UE that belong to its UE policy", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfSubscribesToUePolicyMessages.watch : Watch pcfSubscribesToUePolicyMessages where read := amfDeeds "pcf subscribes to ue policy messages"

/-- When it may subscribe. -/
def messagesMayBeSubscribedToCases : List CommonDuty := [
  ⟨"subscribes to N1 messages or N2 information of a certain class", [["it is a consumer of Namf_Communication"]]⟩]
/-- A network function may subscribe to the N1 messages of a certain class, such as LPP or UPDP, or to the N2 information of a certain class. -/
abbrev messagesMayBeSubscribedTo : Rule (AmfDeed "messages may be subscribed to") where
  sources := [⟨"29.518", "5.2.2.3.3.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue messagesMayBeSubscribedToCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "subscribes to N1 messages or N2 information of a certain class", told := [("it is a consumer of Namf_Communication", true)], done := true }
  broken := { nfType := "SMF", deed := "subscribes to N1 messages or N2 information of a certain class", told := [("it is a consumer of Namf_Communication", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesMayBeSubscribedTo.watch : Watch messagesMayBeSubscribedTo where read := amfDeeds "messages may be subscribed to"

/-- A subscription names the class of the N1 messages, of the N2 information, or of both, and for each of them the URI for the notification. -/
abbrev messageSubscriptionNamesItsClass : Rule (AmfSent "message subscription names its class") where
  sources := [⟨"29.518", "5.2.2.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.invokes ["N1N2MessageSubscribe"]
  demands x := (x.shows (["n1MessageClass"], "") || x.shows (["n2InformationClass"], "")) && (!x.shows (["n1MessageClass"], "") || x.shows (["n1NotifyCallbackUri"], "")) && (!x.shows (["n2InformationClass"], "") || x.shows (["n2NotifyCallbackUri"], ""))
  respected := { sent := procedureAsk "N1N2MessageSubscribe" "{\"n1MessageClass\":\"UPDP\",\"n1NotifyCallbackUri\":\"http://smf1.example.com/notify/7\"}" }
  broken := { sent := procedureAsk "N1N2MessageSubscribe" "{\"n2InformationClass\":\"NRPPa\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageSubscriptionNamesItsClass.watch : Watch messageSubscriptionNamesItsClass where read := amfMessages "message subscription names its class"

/-- Where the URI stands. -/
def messageSubscriptionHasItsUriContents : List ProcedureContent := [
  ⟨"N1N2MessageSubscribe", 201, [[]], [], [], ["(header)", "location"], []⟩]
/-- The answer 201 to a subscription has the URI of the new subscription in its Location header. -/
abbrev messageSubscriptionHasItsUri : Rule (AmfSent "message subscription has its uri") where
  sources := [⟨"29.518", "5.2.2.3.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents messageSubscriptionHasItsUriContents).isEmpty
  demands x := (x.contents messageSubscriptionHasItsUriContents).all x.contains
  respected := { sent := procedureAnswer "N1N2MessageSubscribe" 201 (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "N1N2MessageSubscribe" 201 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageSubscriptionHasItsUri.watch : Watch messageSubscriptionHasItsUri where read := amfMessages "message subscription has its uri"

/-- The codes of success. -/
def messageSubscriptionAnswersHaveTheirCodeCodes : List ProcedureAnswer := [
  ⟨"N1N2MessageSubscribe", [[]], [], [201]⟩,
  ⟨"N1N2MessageUnSubscribe", [[]], [], [204]⟩]
/-- An accepted subscription is answered with 201, and an accepted end of a subscription with 204. -/
abbrev messageSubscriptionAnswersHaveTheirCode : Rule (AmfSent "message subscription answers have their code") where
  sources := [⟨"29.518", "5.2.2.3.3.1"⟩, ⟨"29.518", "5.2.2.3.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers messageSubscriptionAnswersHaveTheirCodeCodes).isEmpty
  demands x := (x.answers messageSubscriptionAnswersHaveTheirCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "N1N2MessageSubscribe" 201 (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "N1N2MessageUnSubscribe" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageSubscriptionAnswersHaveTheirCode.watch : Watch messageSubscriptionAnswersHaveTheirCode where read := amfMessages "message subscription answers have their code"

/-- What the answer means. -/
def endedSubscriptionIsDeletedCases : List CommonDuty := [
  ⟨"has deleted the subscription resource", [["it answers 204 to N1N2MessageUnSubscribe"]]⟩]
/-- When the AMF answers that it accepts the end of a subscription to messages, it has deleted this subscription. -/
abbrev endedSubscriptionIsDeleted : Rule (AmfDeed "ended subscription is deleted") where
  sources := [⟨"29.518", "5.2.2.3.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue endedSubscriptionIsDeletedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "has deleted the subscription resource", told := [("it answers 204 to N1N2MessageUnSubscribe", true)], done := true }
  broken := { nfType := "AMF", deed := "has deleted the subscription resource", told := [("it answers 204 to N1N2MessageUnSubscribe", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedSubscriptionIsDeleted.watch : Watch endedSubscriptionIsDeleted where read := amfDeeds "ended subscription is deleted"

/-- The codes and the application errors, from the tables of 6.1.3.3.3.1 and 6.1.3.4.3.1. -/
def messageSubscriptionFailures : List ProcedureFailure := [
  commFailureRow .unsubscribeMessages,
  commFailureRow .subscribeMessages]
/-- A subscription or the end of one that fails or is redirected is answered with a code that the table of its operation lists (`messageSubscriptionFailures`), or with an error code that 29.500 makes mandatory for the method. -/
abbrev failedMessageSubscriptionHasAListedCode : Rule (AmfSent "failed message subscription has alisted code") where
  sources := [⟨"29.518", "5.2.2.3.3.1"⟩, ⟨"29.518", "5.2.2.3.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures messageSubscriptionFailures).isEmpty
  demands x := (x.failures messageSubscriptionFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "N1N2MessageUnSubscribe" 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}" }
  broken := { sent := procedureAnswer "N1N2MessageSubscribe" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedMessageSubscriptionHasAListedCode.watch : Watch failedMessageSubscriptionHasAListedCode where read := amfMessages "failed message subscription has alisted code"

/-- An answer 4xx or 5xx to one of them has the body of these tables, problem details; for a code with application errors, their cause is one of these, or one that 29.500 has for the code. -/
abbrev failedMessageSubscriptionIsExplained : Rule (AmfSent "failed message subscription is explained") where
  sources := [⟨"29.518", "5.2.2.3.3.1"⟩, ⟨"29.518", "5.2.2.3.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && !(x.failures messageSubscriptionFailures).isEmpty
  demands x := (x.failures messageSubscriptionFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "N1N2MessageUnSubscribe" 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}" }
  broken := { sent := procedureAnswer "N1N2MessageSubscribe" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedMessageSubscriptionIsExplained.watch : Watch failedMessageSubscriptionIsExplained where read := amfMessages "failed message subscription is explained"

/-- The code of success. -/
def failureNoticeIsAcknowledgedCodes : List ProcedureAnswer := [
  ⟨"N1N2TransferFailureNotification", [[]], [], [204]⟩]
/-- The consumer answers the notification of a failed transfer with 204. -/
abbrev failureNoticeIsAcknowledged : Rule (AmfSent "failure notice is acknowledged") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isSuccess && !(x.answers failureNoticeIsAcknowledgedCodes).isEmpty
  demands x := (x.answers failureNoticeIsAcknowledgedCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "N1N2TransferFailureNotification" 204 }
  broken := { sent := procedureAnswer "N1N2TransferFailureNotification" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureNoticeIsAcknowledged.watch : Watch failureNoticeIsAcknowledged where read := amfMessages "failure notice is acknowledged"

/-- The codes, from the table of 6.1.5.6.3.1. -/
def failureNoticeFailures : List ProcedureFailure := [
  commFailureRow .notifyFailure]
/-- A notification of a failed transfer that fails or is redirected is answered with a code of the table of 6.1.5.6.3.1 (`failureNoticeFailures`), or with an error code that 29.500 makes mandatory for a POST. -/
abbrev refusedFailureNoticeHasAListedCode : Rule (AmfSent "refused failure notice has alisted code") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.failures failureNoticeFailures).isEmpty
  demands x := (x.failures failureNoticeFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "N1N2TransferFailureNotification" 400 "{\"cause\":\"INVALID_MSG_FORMAT\"}" }
  broken := { sent := procedureAnswer "N1N2TransferFailureNotification" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedFailureNoticeHasAListedCode.watch : Watch refusedFailureNoticeHasAListedCode where read := amfMessages "refused failure notice has alisted code"

/-- An answer 4xx or 5xx to this notification has problem details, as the table says. -/
abbrev refusedFailureNoticeIsExplained : Rule (AmfSent "refused failure notice is explained") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && 400 ≤ x.status && !(x.failures failureNoticeFailures).isEmpty
  demands x := (x.failures failureNoticeFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "N1N2TransferFailureNotification" 400 "{\"cause\":\"INVALID_MSG_FORMAT\"}" }
  broken := { sent := procedureAnswer "N1N2TransferFailureNotification" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedFailureNoticeIsExplained.watch : Watch refusedFailureNoticeIsExplained where read := amfMessages "refused failure notice is explained"

end FiveG.Amf
