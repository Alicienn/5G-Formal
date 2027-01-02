import FiveG.Amf.Communication

/-! What the nodes do with what the messages of the communication service say: how an AMF treats the messages of a UE and the context that it gives or takes, and what a consumer does after an answer (29.518 6.1.3, 6.1.5, 6.1.6). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## Messages of a UE -/

/-- What an AMF does with a request to transfer messages. -/
def transferDuties : List CommonDuty := [
  ⟨"sends the N1 message to the UE", [["the request has an N1 message", "skipInd of the request is false or absent", "the AMF does not reject the request"]]⟩,
  ⟨"discards the N1 message", [["the request has an N1 message", "the UE is idle", "skipInd of the request is true", "the AMF skips the N1 message"]]⟩,
  ⟨"discards the N2 information and the N1 message with it", [["the UE is connected, outside the area of validity of the request", "the AMF skips the N2 information"]]⟩,
  ⟨"keeps the messages until the UE answers the paging", [["the AMF accepted the transfer, and pages the UE"]]⟩,
  ⟨"uses the ARP of the request to decide whether the paging has the Paging Priority", [["the request has arp", "the AMF pages the UE for the request"]]⟩,
  ⟨"uses the priority of the PDU session that it received for the later handling of this priority", [["the request has pduSessionPrio"], ["the context of the PDU session has pduSessionPrio"]]⟩,
  ⟨"finds the LCS-UP context from the SUPI in the URI and the LMF identity in nfId", [["the N1 message of the request is of the class UPP-CM"]]⟩,
  ⟨"notifies the failure on the URI n1n2FailureTxfNotifURI", [["the request has n1n2FailureTxfNotifURI", "the transfer of the messages failed after the AMF accepted it"]]⟩]

/-- An AMF does with a request to transfer messages what the request says: without `skipInd` true it sends the N1 message to the UE; it discards the message that it does not send because of `skipInd`, and the N2 information, with the N1 message if there is one, for a connected UE outside the area of validity; while it pages the UE, it keeps the messages until the UE answers the paging; it uses `arp` to decide whether the paging has the Paging Priority; it uses `pduSessionPrio` for what it does later with the priority of the PDU session; for a message of the class UPP-CM, it finds the LCS-UP context from the SUPI in the URI and the LMF in `nfId`; it notifies a failure of the transfer on `n1n2FailureTxfNotifURI`. -/
abbrev messagesAreTreatedAsAsked : Rule (AmfDeed "messages are treated as asked") where
  sources := [⟨"29.518", "6.1.3.5.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.37"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue transferDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "keeps the messages until the UE answers the paging", told := [("the AMF accepted the transfer, and pages the UE", true)], done := true }
  broken := { nfType := "AMF", deed := "keeps the messages until the UE answers the paging", told := [("the AMF accepted the transfer, and pages the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesAreTreatedAsAsked.watch : Watch messagesAreTreatedAsAsked where read := amfDeeds "messages are treated as asked"

/-- What `skipInd` recommends. -/
def skipDuties : List CommonDuty := [
  ⟨"skips the N1 message", [["the request has an N1 message", "the UE is idle", "skipInd of the request is true"]]⟩]

/-- With `skipInd` true in the request, the AMF should not send the N1 message to a UE that is idle. -/
abbrev idleUeIsSpared : Rule (AmfDeed "idle ue is spared") where
  sources := [⟨"29.518", "6.1.6.2.18"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue skipDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "skips the N1 message", told := [("the request has an N1 message", true), ("the UE is idle", true), ("skipInd of the request is true", true)], done := true }
  broken := { nfType := "AMF", deed := "skips the N1 message", told := [("the request has an N1 message", true), ("the UE is idle", true), ("skipInd of the request is true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleUeIsSpared.watch : Watch idleUeIsSpared where read := amfDeeds "idle ue is spared"

/-- When an AMF may create a resource for messages. -/
def storageOptions : List CommonDuty := [
  ⟨"creates a resource to store the messages", [["asynchronous communication is used for the transfer"], ["the AMF pages the UE for the request"]]⟩]

/-- An AMF may create a resource to store the N1 message or the N2 information of a transfer, as when the transfer is an asynchronous one or when it pages the UE; what is to be done is in 5.2.2.3.1.2. -/
abbrev messagesMayBeStored : Rule (AmfDeed "messages may be stored") where
  sources := [⟨"29.518", "6.1.3.5.3.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue storageOptions
  demands x := x.done
  respected := { nfType := "AMF", deed := "creates a resource to store the messages", told := [("asynchronous communication is used for the transfer", true)], done := true }
  broken := { nfType := "AMF", deed := "creates a resource to store the messages", told := [("asynchronous communication is used for the transfer", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesMayBeStored.watch : Watch messagesMayBeStored where read := amfDeeds "messages may be stored"

/-- Where the identity of the sending SMF is, when the request has an N1 message. -/
def containerDuties : List CommonDuty := [
  ⟨"takes the identity of the sending SMF from nfId in n1MessageContainer", [["the request has n1MessageContainer"]]⟩]

/-- When a transfer has `n1MessageContainer`, the SMF and the AMF should use `nfId` of this container as the identity of the SMF that sends the request. -/
abbrev sendingSmfIsFoundInTheContainer : Rule (AmfDeed "sending smf is found in the container") where
  sources := [⟨"29.518", "6.1.6.2.18"⟩]
  strength := .should
  actors := ["AMF", "SMF"]
  applies x := x.isNf && ["AMF", "SMF"].contains x.nfType && x.isDue containerDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the identity of the sending SMF from nfId in n1MessageContainer", told := [("the request has n1MessageContainer", true)], done := true }
  broken := { nfType := "AMF", deed := "takes the identity of the sending SMF from nfId in n1MessageContainer", told := [("the request has n1MessageContainer", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendingSmfIsFoundInTheContainer.watch : Watch sendingSmfIsFoundInTheContainer where read := amfDeeds "sending smf is found in the container"

/-- What an SMF does with a paging policy indicator of the UPF. -/
def ppiDuties : List CommonDuty := [
  ⟨"maps the DSCP to a paging policy indicator from 0 to 7", [["the UPF gave a paging policy indicator as a DSCP", "the SMF sets ppi in the request"]]⟩]

/-- An SMF that wants to give in a transfer the paging policy indicator that it received from the UPF, a DSCP of 0 to 63, maps it to one of 0 to 7. -/
abbrev pagingPolicyIsMapped : Rule (AmfDeed "paging policy is mapped") where
  sources := [⟨"29.518", "6.1.6.2.18"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue ppiDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "maps the DSCP to a paging policy indicator from 0 to 7", told := [("the UPF gave a paging policy indicator as a DSCP", true), ("the SMF sets ppi in the request", true)], done := true }
  broken := { nfType := "SMF", deed := "maps the DSCP to a paging policy indicator from 0 to 7", told := [("the UPF gave a paging policy indicator as a DSCP", true), ("the SMF sets ppi in the request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingPolicyIsMapped.watch : Watch pagingPolicyIsMapped where read := amfDeeds "paging policy is mapped"

/-- How an LMF finds the connection of a UPP-CM message. -/
def lmfDuties : List CommonDuty := [
  ⟨"finds the LCS-UPP connection from the SUPI of the UE", [["the notified N1 message belongs to a UPP-CM procedure"]]⟩]

/-- An LMF that receives an N1 message of a UPP-CM procedure finds the LCS-UPP connection from the SUPI of the UE. -/
abbrev lmfFindsTheConnectionFromTheSupi : Rule (AmfDeed "lmf finds the connection from the supi") where
  sources := [⟨"29.518", "6.1.6.2.16"⟩]
  strength := .must
  actors := ["LMF"]
  applies x := x.isNf && x.nfType == "LMF" && x.isDue lmfDuties
  demands x := x.done
  respected := { nfType := "LMF", deed := "finds the LCS-UPP connection from the SUPI of the UE", told := [("the notified N1 message belongs to a UPP-CM procedure", true)], done := true }
  broken := { nfType := "LMF", deed := "finds the LCS-UPP connection from the SUPI of the UE", told := [("the notified N1 message belongs to a UPP-CM procedure", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lmfFindsTheConnectionFromTheSupi.watch : Watch lmfFindsTheConnectionFromTheSupi where read := amfDeeds "lmf finds the connection from the supi"

/-- What a consumer leaves out while the AMF asks it to wait. -/
def throttleDuties : List CommonDuty := [
  ⟨"sends a new request to transfer messages", [["the notification of a failure gave retryAfter, and this time runs"]]⟩]

/-- While the time in `retryAfter` of the notification of a failure runs, the consumer should not send a new request to transfer messages. -/
abbrev throttledConsumerWaits : Rule (AmfDeed "throttled consumer waits") where
  sources := [⟨"29.518", "6.1.6.2.30"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue throttleDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "sends a new request to transfer messages", told := [("the notification of a failure gave retryAfter, and this time runs", true)], done := false }
  broken := { nfType := "SMF", deed := "sends a new request to transfer messages", told := [("the notification of a failure gave retryAfter, and this time runs", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def throttledConsumerWaits.watch : Watch throttledConsumerWaits where read := amfDeeds "throttled consumer waits"

/-- What a consumer leaves out after an answer with `highestPrioArp`. -/
def priorityDuties : List CommonDuty := [
  ⟨"sends a request to transfer messages for the same UE", [["an earlier answer gave highestPrioArp", "the time in retryAfter is not over", "the ARP of the request has the same or a lower priority than highestPrioArp"]]⟩]

/-- After an answer with `highestPrioArp`, and until the time in `retryAfter` is over, the consumer sends no request to transfer messages for the same UE whose ARP has the same priority as this one or a lower one. -/
abbrev higherPriorityPagingIsRespected : Rule (AmfDeed "higher priority paging is respected") where
  sources := [⟨"29.518", "6.1.6.2.32"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue priorityDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "sends a request to transfer messages for the same UE", told := [("an earlier answer gave highestPrioArp", true), ("the time in retryAfter is not over", true), ("the ARP of the request has the same or a lower priority than highestPrioArp", true)], done := false }
  broken := { nfType := "SMF", deed := "sends a request to transfer messages for the same UE", told := [("an earlier answer gave highestPrioArp", true), ("the time in retryAfter is not over", true), ("the ARP of the request has the same or a lower priority than highestPrioArp", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def higherPriorityPagingIsRespected.watch : Watch higherPriorityPagingIsRespected where read := amfDeeds "higher priority paging is respected"

/-- How a consumer finds the transfer of a failure. -/
def matchDuties : List CommonDuty := [
  ⟨"finds by n1n2MsgDataUri the UE or the session of the transfer that failed", [["the consumer received the notification of a failure, and the answer to the transfer had a Location header"]]⟩]

/-- A consumer finds the UE or the session, for which it sent the transfer that the notification of a failure is about, by `n1n2MsgDataUri`, the URI that the answer to this transfer gave in its Location header. -/
abbrev failureIsMatchedByItsUri : Rule (AmfDeed "failure is matched by its uri") where
  sources := [⟨"29.518", "6.1.6.2.30"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue matchDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "finds by n1n2MsgDataUri the UE or the session of the transfer that failed", told := [("the consumer received the notification of a failure, and the answer to the transfer had a Location header", true)], done := true }
  broken := { nfType := "SMF", deed := "finds by n1n2MsgDataUri the UE or the session of the transfer that failed", told := [("the consumer received the notification of a failure, and the answer to the transfer had a Location header", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIsMatchedByItsUri.watch : Watch failureIsMatchedByItsUri where read := amfDeeds "failure is matched by its uri"

/-- What the receiver of an object leaves without effect. -/
def ignoredAttributes : List CommonDuty := [
  ⟨"ignores messageIdentifier", [["pwsContainer carries a PWS Failure Indication or a PWS Restart Indication"]]⟩,
  ⟨"ignores serialNumber", [["pwsContainer carries a PWS Failure Indication or a PWS Restart Indication"]]⟩,
  ⟨"ignores n2NotifySubscriptionId", [[plannedRemovalWithUdsf, "n2NotifySubscriptionId is empty"]]⟩]

/-- The receiver ignores `messageIdentifier` and `serialNumber` of PWS information that carries a PWS Failure Indication or a PWS Restart Indication; a consumer ignores the empty `n2NotifySubscriptionId` of a notification in the planned removal of an AMF with UDSF. -/
abbrev someAttributesAreIgnored : Rule (AmfDeed "some attributes are ignored") where
  sources := [⟨"29.518", "6.1.6.2.14"⟩, ⟨"29.518", "6.1.6.2.29"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.isDue ignoredAttributes
  demands x := x.done
  respected := { nfType := "SMF", deed := "ignores messageIdentifier", told := [("pwsContainer carries a PWS Failure Indication or a PWS Restart Indication", true)], done := true }
  broken := { nfType := "SMF", deed := "ignores messageIdentifier", told := [("pwsContainer carries a PWS Failure Indication or a PWS Restart Indication", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someAttributesAreIgnored.watch : Watch someAttributesAreIgnored where read := amfDeeds "some attributes are ignored"

/-- What an AMF may do with the identity of a warning centre. -/
def centreOptions : List CommonDuty := [
  ⟨"uses nfId to see whether the same CBCF or PWS-IWF has subscribed to the answers of the RAN", [["the request is for public warning, and has nfId"]]⟩]

/-- An AMF may use `nfId` of PWS information, or of a subscription for the class PWS, to see whether the same CBCF or PWS-IWF has subscribed to the answers of the RAN. -/
abbrev warningCentreMayBeRecognised : Rule (AmfDeed "warning centre may be recognised") where
  sources := [⟨"29.518", "6.1.6.2.10"⟩, ⟨"29.518", "6.1.6.2.29"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue centreOptions
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses nfId to see whether the same CBCF or PWS-IWF has subscribed to the answers of the RAN", told := [("the request is for public warning, and has nfId", true)], done := true }
  broken := { nfType := "AMF", deed := "uses nfId to see whether the same CBCF or PWS-IWF has subscribed to the answers of the RAN", told := [("the request is for public warning, and has nfId", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningCentreMayBeRecognised.watch : Watch warningCentreMayBeRecognised where read := amfDeeds "warning centre may be recognised"

/-! ## Public warning -/

/-- What an AMF may do with the messages of public warning that it receives from the access network. -/
def warningOptions : List CommonDuty := [
  ⟨"processes N2 information of public warning before it encodes it again and passes it on", [["the AMF received N2 information of public warning"]]⟩,
  ⟨"gathers the broadcast completed area lists of the NG-RAN nodes for one message, by serial number and message identifier", [["a subscription exists for the class PWS-BCAL", "the N2 message is a Write-Replace Warning Response"]]⟩,
  ⟨"sends the message type, the message identifier, the serial number and the gathered broadcast completed area list", [["a subscription exists for the class PWS-BCAL", "the N2 message is a Write-Replace Warning Response"]]⟩,
  ⟨"gathers the broadcast cancelled area lists of the NG-RAN nodes for one message, by serial number and message identifier", [["a subscription exists for the class PWS-BCAL", "the N2 message is a PWS Cancel Response"]]⟩,
  ⟨"sends the message type, the message identifier, the serial number and the gathered broadcast cancelled area list", [["a subscription exists for the class PWS-BCAL", "the N2 message is a PWS Cancel Response"]]⟩,
  ⟨"passes on the content of the indication in the container of N2 information", [["a subscription exists for the class PWS-RF", "the N2 message is a PWS Restart Indication"], ["a subscription exists for the class PWS-RF", "the N2 message is a PWS Failure Indication"]]⟩]

/-- An AMF may process the N2 information of public warning before it encodes it again and passes it on. With a subscription for the class PWS-BCAL, it may gather the lists of areas that the NG-RAN nodes gave for one message, known by its serial number and its message identifier: of the areas where the broadcast is complete, or where it is cancelled; and it may send the gathered list with the message type, the message identifier and the serial number. With a subscription for PWS-RF, it may pass on the content of a PWS Restart Indication or of a PWS Failure Indication. -/
abbrev warningAnswersMayBeProcessed : Rule (AmfDeed "warning answers may be processed") where
  sources := [⟨"29.518", "6.1.6.4.3.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue warningOptions
  demands x := x.done
  respected := { nfType := "AMF", deed := "gathers the broadcast completed area lists of the NG-RAN nodes for one message, by serial number and message identifier", told := [("a subscription exists for the class PWS-BCAL", true), ("the N2 message is a Write-Replace Warning Response", true)], done := true }
  broken := { nfType := "AMF", deed := "gathers the broadcast completed area lists of the NG-RAN nodes for one message, by serial number and message identifier", told := [("a subscription exists for the class PWS-BCAL", true), ("the N2 message is a Write-Replace Warning Response", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningAnswersMayBeProcessed.watch : Watch warningAnswersMayBeProcessed where read := amfDeeds "warning answers may be processed"

/-- When an AMF may give `bcEmptyAreaList`. -/
def emptyAreaOptions : List CommonDuty := [
  ⟨"gives bcEmptyAreaList in the notification", [["a subscription exists for the class PWS-BCAL", "the N2 message is a Write-Replace Warning Response", "the N2 message has no broadcast completed area list"], ["a subscription exists for the class PWS-BCAL", "the N2 message is a PWS Cancel Response", "the N2 message has no broadcast cancelled area list"]]⟩]

/-- In the notification for a subscription of the class PWS-BCAL, the AMF may give `bcEmptyAreaList` when the answer of the access network has no list of areas: the broadcast completed area list of a Write-Replace Warning Response, or the broadcast cancelled area list of a PWS Cancel Response. -/
abbrev emptyAreasMayBeTold : Rule (AmfDeed "empty areas may be told") where
  sources := [⟨"29.518", "6.1.6.4.3.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue emptyAreaOptions
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives bcEmptyAreaList in the notification", told := [("a subscription exists for the class PWS-BCAL", true), ("the N2 message is a Write-Replace Warning Response", true), ("the N2 message has no broadcast completed area list", true)], done := true }
  broken := { nfType := "AMF", deed := "gives bcEmptyAreaList in the notification", told := [("a subscription exists for the class PWS-BCAL", true), ("the N2 message is a Write-Replace Warning Response", true), ("the N2 message has no broadcast completed area list", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyAreasMayBeTold.watch : Watch emptyAreasMayBeTold where read := amfDeeds "empty areas may be told"

/-- How N2 information of public warning begins. -/
def messageTypeDuties : List CommonDuty := [
  ⟨"encodes the message type as the first information element", [["the notification carries N2 information of public warning"]]⟩]

/-- In every notification of N2 information of no UE for public warning, the message type is there and is the first information element encoded, so that the receiver can decode the others. -/
abbrev messageTypeComesFirst : Rule (AmfDeed "message type comes first") where
  sources := [⟨"29.518", "6.1.6.4.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue messageTypeDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "encodes the message type as the first information element", told := [("the notification carries N2 information of public warning", true)], done := true }
  broken := { nfType := "AMF", deed := "encodes the message type as the first information element", told := [("the notification carries N2 information of public warning", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageTypeComesFirst.watch : Watch messageTypeComesFirst where read := amfDeeds "message type comes first"

/-! ## The context of a UE -/

/-- What a target AMF does with the context that it received. -/
def receiverDuties : List CommonDuty := [
  ⟨"takes restrictedPrimaryRatList as the RAT types that are restricted as primary RAT", [["the AMF supports the two lists of RAT types", "the received context has restrictedPrimaryRatList"]]⟩,
  ⟨"takes restrictedSecondaryRatList as the RAT types that are restricted as secondary RAT", [["the AMF supports the two lists of RAT types", "the received context has restrictedSecondaryRatList"]]⟩,
  ⟨"takes restrictedRatList as the RAT types that are restricted", [["the AMF does not support the two lists of RAT types", "the received context has restrictedRatList"], ["the received context has neither restrictedPrimaryRatList nor restrictedSecondaryRatList", "the received context has restrictedRatList"]]⟩,
  ⟨"determines the restriction of enhanced coverage again from the subscription data and the 5GMM capability, and compares it with the one received", [["the received context has ecRestrictionDataWb"], ["the received context has ecRestrictionDataNb"]]⟩,
  ⟨"goes on with enhanced coverage as 23.501 5.31.12 says", [["the restriction of enhanced coverage that the AMF determined is another one than that received"]]⟩,
  ⟨"asks the PCF for an AM policy", [["the received context has amPolicyReqTriggerList", "one of the triggers of the AM policy is met"]]⟩,
  ⟨"asks the PCF for a UE policy", [["the received context has uePolicyReqTriggerList", "one of the triggers of the UE policy is met"]]⟩,
  ⟨"uses voSupportMatchInd to set the indication of IMS voice over PS sessions over 3GPP access, as 23.501 5.16.3.2 says", [["the received context has voSupportMatchInd"]]⟩,
  ⟨"deletes the parameters on the expected behaviour of the UE", [["the time validityTime of these parameters is over"]]⟩]

/-- A target AMF uses the context of a UE as the text says. It takes the lists of RAT types restricted as primary and as secondary RAT when it supports them and received them, and otherwise `restrictedRatList`. It determines the restriction of enhanced coverage again from the subscription data and the 5GMM capability, compares it with what it received, and when it changed goes on as 23.501 5.31.12 says. It uses the triggers of the AM and UE policies to ask the PCF for a policy when one is met. It uses the priority of a PDU session. It deletes the parameters on the expected behaviour of the UE when their validity ends. It uses `voSupportMatchInd` to set the indication of IMS voice. -/
abbrev receivedContextIsUsed : Rule (AmfDeed "received context is used") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue receiverDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "determines the restriction of enhanced coverage again from the subscription data and the 5GMM capability, and compares it with the one received", told := [("the received context has ecRestrictionDataWb", true)], done := true }
  broken := { nfType := "AMF", deed := "determines the restriction of enhanced coverage again from the subscription data and the 5GMM capability, and compares it with the one received", told := [("the received context has ecRestrictionDataWb", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedContextIsUsed.watch : Watch receivedContextIsUsed where read := amfDeeds "received context is used"

/-- What an AMF does with the callback of the PCF for the UE. -/
def callbackDuties : List CommonDuty := [
  ⟨"looks whether the slice and the data network of the new PDU session are in smPolicyNotifyPduList", [["the received context has smPolicyNotifyPduList and pcfUeCallbackInfo", "a PDU session is being established, without roaming or with local breakout"]]⟩,
  ⟨"gives the SMF in the creation of the SM context the callback information of the PCF for the UE and the indication to notify SM policy association events", [["the received context has smPolicyNotifyPduList and pcfUeCallbackInfo", "the slice and the data network of the new PDU session are in smPolicyNotifyPduList"]]⟩]

/-- With `smPolicyNotifyPduList` and `pcfUeCallbackInfo` from the old AMF, the AMF looks, when a PDU session without roaming or with local breakout is established, whether its slice and its data network are in the list; when they are, it gives the SMF, in the Create SM Context service operation, the callback information of the PCF for the UE and the indication that the events of the SM policy association are to be notified. -/
abbrev policyEventsReachTheSmf : Rule (AmfDeed "policy events reach the smf") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue callbackDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the SMF in the creation of the SM context the callback information of the PCF for the UE and the indication to notify SM policy association events", told := [("the received context has smPolicyNotifyPduList and pcfUeCallbackInfo", true), ("the slice and the data network of the new PDU session are in smPolicyNotifyPduList", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the SMF in the creation of the SM context the callback information of the PCF for the UE and the indication to notify SM policy association events", told := [("the received context has smPolicyNotifyPduList and pcfUeCallbackInfo", true), ("the slice and the data network of the new PDU session are in smPolicyNotifyPduList", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyEventsReachTheSmf.watch : Watch policyEventsReachTheSmf where read := amfDeeds "policy events reach the smf"

/-- What a target AMF does with the address of an SM context. -/
def abroadDuties : List CommonDuty := [
  ⟨"puts interPlmnApiRoot in place of the apiRoot of smContextRef", [["the UE moves between PLMNs", "the context of the PDU session has interPlmnApiRoot"]]⟩,
  ⟨"sends the resulting smContextRef in the request to create the SM context", [["the UE moves between PLMNs", "the context of the PDU session has interPlmnApiRoot"]]⟩]

/-- In a mobility between PLMNs, when `interPlmnApiRoot` is there, the target AMF puts it in place of the apiRoot of `smContextRef`, and sends the result in the request to create the SM context to the target V-SMF or I-SMF or to the anchor SMF. -/
abbrev sessionContextIsMovedAbroad : Rule (AmfDeed "session context is moved abroad") where
  sources := [⟨"29.518", "6.1.6.2.37"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue abroadDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "puts interPlmnApiRoot in place of the apiRoot of smContextRef", told := [("the UE moves between PLMNs", true), ("the context of the PDU session has interPlmnApiRoot", true)], done := true }
  broken := { nfType := "AMF", deed := "puts interPlmnApiRoot in place of the apiRoot of smContextRef", told := [("the UE moves between PLMNs", true), ("the context of the PDU session has interPlmnApiRoot", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionContextIsMovedAbroad.watch : Watch sessionContextIsMovedAbroad where read := amfDeeds "session context is moved abroad"

/-- What a source AMF does not transfer. -/
def keptBack : List CommonDuty := [
  ⟨"transfers the context of the PDU session", [["the target AMF does not support this PDU session"], ["the PDU session is a multi-access one", "the target AMF does not support ATSSS"]]⟩]

/-- A PDU session that the target AMF does not support is not transferred, such as a multi-access PDU session when the target AMF does not support ATSSS. -/
abbrev unsupportedSessionsStay : Rule (AmfDeed "unsupported sessions stay") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue keptBack
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "transfers the context of the PDU session", told := [("the target AMF does not support this PDU session", true)], done := false }
  broken := { nfType := "AMF", deed := "transfers the context of the PDU session", told := [("the target AMF does not support this PDU session", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedSessionsStay.watch : Watch unsupportedSessionsStay where read := amfDeeds "unsupported sessions stay"

/-- What a source AMF does before it gives the context of a UE. -/
def senderDuties : List CommonDuty := [
  ⟨"stores the UE radio capability and the UE radio capability for paging", [["the access network gave the UE radio capability and the one for paging"]]⟩,
  ⟨"gives the target AMF the UE radio capability and the UE radio capability for paging", [["the AMF has stored the UE radio capability and the one for paging", "a mobility between AMFs takes place", "the AMF leaves the radio capabilities out for no reason of RACS"]]⟩,
  ⟨"sends the partially allowed slices in allowedNssai", [["some slices are partially allowed", "the target AMF does not support PAR-NS"]]⟩,
  ⟨"stores the UE radio capability identity of the newly selected PLMN in the UE context", [["the AMF supports RACS, and found in a service request that the selected PLMN is another one than the registered PLMN"]]⟩,
  ⟨"gives the target AMF the UE radio capability identity of the newly selected PLMN", [["the AMF supports RACS, and found in a service request that the selected PLMN is another one than the registered PLMN", "a mobility between AMFs takes place"]]⟩]

/-- A source AMF stores the UE radio capability, and the one for paging, that it received from the access network, and gives them to the target AMF in a mobility between AMFs. It sends the slices that are partially allowed in `allowedNssai` when the target AMF does not support PAR-NS. With RACS, when it finds in a service request that the selected PLMN is not the registered one, it stores the UE radio capability identity of the new PLMN, and gives it to the target AMF in a later mobility. -/
abbrev contextIsGivenAsSaid : Rule (AmfDeed "context is given as said") where
  sources := [⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.4.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue senderDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the partially allowed slices in allowedNssai", told := [("some slices are partially allowed", true), ("the target AMF does not support PAR-NS", true)], done := true }
  broken := { nfType := "AMF", deed := "sends the partially allowed slices in allowedNssai", told := [("some slices are partially allowed", true), ("the target AMF does not support PAR-NS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextIsGivenAsSaid.watch : Watch contextIsGivenAsSaid where read := amfDeeds "context is given as said"

/-- How an AMF fills the slice of a PDU session in a handover. -/
def sliceDuties : List CommonDuty := [
  ⟨"sets sNssai to the slice of the serving PLMN mapped from homePlmnSnssai", [[homeRouted, "the AMF changes", "the handover is one from EPS to 5GS", "the AMF is the source AMF"], [homeRouted, "the AMF changes", "the handover is one between visited PLMNs", "the AMF is the initial AMF"], [homeRouted, "the AMF changes", "the handover is one from the home PLMN to a visited PLMN", "the AMF is the initial AMF"]]⟩]

/-- For a home-routed PDU session in a handover with a change of the AMF, the AMF that sends N2 information to the target AMF sets `sNssai` to the slice of the serving PLMN to which the slice of the home PLMN in `homePlmnSnssai` is mapped: the source AMF in a handover from EPS to 5GS, and the initial AMF in a handover between visited PLMNs or from the home PLMN to a visited one. -/
abbrev servingSliceIsMapped : Rule (AmfDeed "serving slice is mapped") where
  sources := [⟨"29.518", "6.1.6.2.26"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue sliceDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "sets sNssai to the slice of the serving PLMN mapped from homePlmnSnssai", told := [(homeRouted, true), ("the AMF changes", true), ("the handover is one from EPS to 5GS", true), ("the AMF is the source AMF", true)], done := true }
  broken := { nfType := "AMF", deed := "sets sNssai to the slice of the serving PLMN mapped from homePlmnSnssai", told := [(homeRouted, true), ("the AMF changes", true), ("the handover is one from EPS to 5GS", true), ("the AMF is the source AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingSliceIsMapped.watch : Watch servingSliceIsMapped where read := amfDeeds "serving slice is mapped"

/-- What a new AMF does in Indirect Network Sharing. -/
def sharingDuties : List CommonDuty := [
  ⟨"deletes the UE radio capability identity received from the old AMF", [["Indirect Network Sharing is used", "the AMF supports RACS", "the UE moved between the AMFs of the participating and of the hosting operator", "the old AMF gave a UE radio capability identity", "the policy of the operator does not say explicitly that the identity may be kept"]]⟩]

/-- With Indirect Network Sharing, a new AMF that supports RACS deletes the UE radio capability identity that it received from the old AMF when the UE moved between the networks of the participating and of the hosting operator, unless the policy of the operator says explicitly that it may be kept. -/
abbrev capabilityIdentityIsDeleted : Rule (AmfDeed "capability identity is deleted") where
  sources := [⟨"29.518", "6.1.6.2.34"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue sharingDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "deletes the UE radio capability identity received from the old AMF", told := [("Indirect Network Sharing is used", true), ("the AMF supports RACS", true), ("the UE moved between the AMFs of the participating and of the hosting operator", true), ("the old AMF gave a UE radio capability identity", true), ("the policy of the operator does not say explicitly that the identity may be kept", true)], done := true }
  broken := { nfType := "AMF", deed := "deletes the UE radio capability identity received from the old AMF", told := [("Indirect Network Sharing is used", true), ("the AMF supports RACS", true), ("the UE moved between the AMFs of the participating and of the hosting operator", true), ("the old AMF gave a UE radio capability identity", true), ("the policy of the operator does not say explicitly that the identity may be kept", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityIdentityIsDeleted.watch : Watch capabilityIdentityIsDeleted where read := amfDeeds "capability identity is deleted"

/-- Where an AMF puts the bindings of the policy associations. -/
def bindingDuties : List CommonDuty := [
  ⟨"gives the binding indication of the AM policy association in pcfAmpBindingInfo", [[thisRelease, "the AMF has the binding indication of the AM policy association"]]⟩,
  ⟨"gives the binding indication of the UE policy association in pcfUepBindingInfo", [[thisRelease, "the AMF has the binding indication of the UE policy association"]]⟩]

/-- An AMF of this release gives the binding indication of the AM policy association in `pcfAmpBindingInfo`, and that of the UE policy association in `pcfUepBindingInfo`, not in the attribute for the level of the binding, which is out of date. -/
abbrev policyBindingsHaveTheirAttribute : Rule (AmfDeed "policy bindings have their attribute") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue bindingDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the binding indication of the AM policy association in pcfAmpBindingInfo", told := [(thisRelease, true), ("the AMF has the binding indication of the AM policy association", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the binding indication of the AM policy association in pcfAmpBindingInfo", told := [(thisRelease, true), ("the AMF has the binding indication of the AM policy association", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyBindingsHaveTheirAttribute.watch : Watch policyBindingsHaveTheirAttribute where read := amfDeeds "policy bindings have their attribute"

/-- Who uses the identity of the public key of the home network. -/
def keyDuties : List CommonDuty := [
  ⟨"uses hNwPubKeyId", [["the AMF belongs to another PLMN than the home PLMN of the UE"], ["the UE is not roaming"]]⟩]

/-- `hNwPubKeyId` is used only by the home PLMN of a roaming UE. -/
abbrev homeKeyIsForTheHomeNetwork : Rule (AmfDeed "home key is for the home network") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue keyDuties
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "uses hNwPubKeyId", told := [("the AMF belongs to another PLMN than the home PLMN of the UE", true)], done := false }
  broken := { nfType := "AMF", deed := "uses hNwPubKeyId", told := [("the AMF belongs to another PLMN than the home PLMN of the UE", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeKeyIsForTheHomeNetwork.watch : Watch homeKeyIsForTheHomeNetwork where read := amfDeeds "home key is for the home network"

/-- What a target AMF may do with what it received. -/
def receiverOptions : List CommonDuty := [
  ⟨"uses smsfId to find the profile of the SMSF among those of the NRF", [["the received context has smsfId"]]⟩,
  ⟨"uses the supported features of the anchor SMF to decide what to do with the PDU session", [["the context of the PDU session has anchorSmfSupportedFeatures"]]⟩,
  ⟨"uses aoiStateList to see whether the presence of the UE in an area has changed", [["the event subscription has aoiStateList"]]⟩]

/-- A target AMF may use `smsfId` to find the profile of the SMSF among those that the NRF gave; the supported features of the anchor SMF to decide what to do; and the states of the areas of interest in the event subscriptions to see whether the presence of the UE has changed, and so has to be reported. -/
abbrev receivedContextMayHelp : Rule (AmfDeed "received context may help") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.66"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue receiverOptions
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses smsfId to find the profile of the SMSF among those of the NRF", told := [("the received context has smsfId", true)], done := true }
  broken := { nfType := "AMF", deed := "uses smsfId to find the profile of the SMSF among those of the NRF", told := [("the received context has smsfId", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedContextMayHelp.watch : Watch receivedContextMayHelp where read := amfDeeds "received context may help"

/-- What a new AMF does when the H-SMF cannot follow. -/
def releaseDuties : List CommonDuty := [
  ⟨"releases the PDU session", [["the V-SMF has to be changed", "the H-SMF does not support a change of the V-SMF"]]⟩]

/-- A new AMF that has to change the V-SMF releases the PDU session when the H-SMF does not support a change of the V-SMF. -/
abbrev sessionIsReleasedWithoutVsmfChange : Rule (AmfDeed "session is released without vsmf change") where
  sources := [⟨"29.518", "6.1.6.2.37"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue releaseDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "releases the PDU session", told := [("the V-SMF has to be changed", true), ("the H-SMF does not support a change of the V-SMF", true)], done := true }
  broken := { nfType := "AMF", deed := "releases the PDU session", told := [("the V-SMF has to be changed", true), ("the H-SMF does not support a change of the V-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionIsReleasedWithoutVsmfChange.watch : Watch sessionIsReleasedWithoutVsmfChange where read := amfDeeds "session is released without vsmf change"

/-- Which function a transferred event subscription names. -/
def subscriberDuties : List CommonDuty := [
  ⟨"gives the type of the intermediate function in subscribingNfType", [["an intermediate function created the event subscription for another function"]]⟩]

/-- When an intermediate function, such as the UDM, created the event subscription for another one, such as the NEF, `subscribingNfType` has the type of the intermediate function. -/
abbrev intermediateFunctionIsNamed : Rule (AmfDeed "intermediate function is named") where
  sources := [⟨"29.518", "6.1.6.2.66"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue subscriberDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the type of the intermediate function in subscribingNfType", told := [("an intermediate function created the event subscription for another function", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the type of the intermediate function in subscribingNfType", told := [("an intermediate function created the event subscription for another function", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediateFunctionIsNamed.watch : Watch intermediateFunctionIsNamed where read := amfDeeds "intermediate function is named"

/-- What a target AMF encodes for a PDU session that it does not accept. -/
def causeDuties : List CommonDuty := [
  ⟨"makes the Handover Preparation Unsuccessful Transfer with a cause", [["the AMF does not accept a PDU session of the created context"]]⟩]

/-- For a PDU session that it does not accept, the target AMF itself makes the Handover Preparation Unsuccessful Transfer, with a cause, since the Handover Command needs it. -/
abbrev unacceptedSessionHasItsCause : Rule (AmfDeed "unaccepted session has its cause") where
  sources := [⟨"29.518", "6.1.6.2.42"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue causeDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "makes the Handover Preparation Unsuccessful Transfer with a cause", told := [("the AMF does not accept a PDU session of the created context", true)], done := true }
  broken := { nfType := "AMF", deed := "makes the Handover Preparation Unsuccessful Transfer with a cause", told := [("the AMF does not accept a PDU session of the created context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unacceptedSessionHasItsCause.watch : Watch unacceptedSessionHasItsCause where read := amfDeeds "unaccepted session has its cause"

/-! ## Bearers, subscriptions and notifications -/

/-- What an AMF does with the EPS bearer identities of a request. -/
def bearerDuties : List CommonDuty := [
  ⟨"releases the EPS bearer identities of releasedEbiList", [["the request has releasedEbiList", "the AMF answers the request with 200"]]⟩]

/-- An AMF that answers a request with `releasedEbiList` releases the EPS bearer identities of this list. -/
abbrev bearersAreReleasedAsAsked : Rule (AmfDeed "bearers are released as asked") where
  sources := [⟨"29.518", "6.1.3.2.4.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue bearerDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "releases the EPS bearer identities of releasedEbiList", told := [("the request has releasedEbiList", true), ("the AMF answers the request with 200", true)], done := true }
  broken := { nfType := "AMF", deed := "releases the EPS bearer identities of releasedEbiList", told := [("the request has releasedEbiList", true), ("the AMF answers the request with 200", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearersAreReleasedAsAsked.watch : Watch bearersAreReleasedAsAsked where read := amfDeeds "bearers are released as asked"

/-- When an AMF may assign fewer identities than asked. -/
def bearerOptions : List CommonDuty := [
  ⟨"assigns only a part of the EPS bearer identities asked for", [["not enough EPS bearer identities are available"]]⟩]

/-- An AMF may assign only a part of the EPS bearer identities that a request asks for when there are not enough of them, as when PDU sessions with a higher ARP have taken too many. -/
abbrev aPartOfTheBearersMayBeAssigned : Rule (AmfDeed "a part of the bearers may be assigned") where
  sources := [⟨"29.518", "6.1.3.2.4.3.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue bearerOptions
  demands x := x.done
  respected := { nfType := "AMF", deed := "assigns only a part of the EPS bearer identities asked for", told := [("not enough EPS bearer identities are available", true)], done := true }
  broken := { nfType := "AMF", deed := "assigns only a part of the EPS bearer identities asked for", told := [("not enough EPS bearer identities are available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aPartOfTheBearersMayBeAssigned.watch : Watch aPartOfTheBearersMayBeAssigned where read := amfDeeds "a part of the bearers may be assigned"

/-- What an SMF does with identities assigned during a handover. -/
def smfBearerDuties : List CommonDuty := [
  ⟨"takes the assigned EPS bearer identities into account", [["the request was sent during an Xn or N2 handover", "the AMF answered 200"]]⟩]

/-- An SMF that receives an answer 200 to its request for EPS bearer identities during an Xn or N2 handover takes the assigned identities into account in what follows. -/
abbrev bearersOfAHandoverCount : Rule (AmfDeed "bearers of a handover count") where
  sources := [⟨"29.518", "6.1.3.2.4.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue smfBearerDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the assigned EPS bearer identities into account", told := [("the request was sent during an Xn or N2 handover", true), ("the AMF answered 200", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the assigned EPS bearer identities into account", told := [("the request was sent during an Xn or N2 handover", true), ("the AMF answered 200", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearersOfAHandoverCount.watch : Watch bearersOfAHandoverCount where read := amfDeeds "bearers of a handover count"

/-- What a replacement does to a subscription. -/
def replaceDuties : List CommonDuty := [
  ⟨"replaces the whole subscription by that of the request", [["the AMF accepts a PUT on the subscription"]]⟩]

/-- A PUT on a subscription to the status of the AMF replaces this subscription completely. -/
abbrev subscriptionIsReplacedWhole : Rule (AmfDeed "subscription is replaced whole") where
  sources := [⟨"29.518", "6.1.3.7.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue replaceDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "replaces the whole subscription by that of the request", told := [("the AMF accepts a PUT on the subscription", true)], done := true }
  broken := { nfType := "AMF", deed := "replaces the whole subscription by that of the request", told := [("the AMF accepts a PUT on the subscription", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionIsReplacedWhole.watch : Watch subscriptionIsReplacedWhole where read := amfDeeds "subscription is replaced whole"

/-- What a removal does to a subscription or a context. -/
def deleteDuties : List CommonDuty := [
  ⟨"deletes the subscription", [["the AMF accepts a DELETE on the subscription"]]⟩,
  ⟨"releases the UE context", [["the AMF accepts the release of the UE context"]]⟩]

/-- An accepted DELETE on a subscription to the status of the AMF, to the messages of a UE or to N2 information of no UE ends this subscription; the release operation releases the context of the UE. -/
abbrev subscriptionIsDeleted : Rule (AmfDeed "subscription is deleted") where
  sources := [⟨"29.518", "6.1.3.2.4.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.10.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue deleteDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "deletes the subscription", told := [("the AMF accepts a DELETE on the subscription", true)], done := true }
  broken := { nfType := "AMF", deed := "deletes the subscription", told := [("the AMF accepts a DELETE on the subscription", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionIsDeleted.watch : Watch subscriptionIsDeleted where read := amfDeeds "subscription is deleted"

/-- What an AMF does when its status changes. -/
def noticeDuties : List CommonDuty := [
  ⟨"creates a notification with its present state", [["the AMF learned of a change of its own status", "a consumer has subscribed to the status of the AMF"]]⟩,
  ⟨"delivers the notification to the callback URI as 29.501 says for Subscribe/Notify", [["the AMF learned of a change of its own status", "a consumer has subscribed to the status of the AMF"]]⟩]

/-- When an AMF learns of a change of its own status, it creates for each consumer that subscribed to it a notification with the present state, and delivers it to the callback URI with the Subscribe/Notify mechanism of 29.501. -/
abbrev statusChangeIsNotified : Rule (AmfDeed "status change is notified") where
  sources := [⟨"29.518", "6.1.5.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue noticeDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "creates a notification with its present state", told := [("the AMF learned of a change of its own status", true), ("a consumer has subscribed to the status of the AMF", true)], done := true }
  broken := { nfType := "AMF", deed := "creates a notification with its present state", told := [("the AMF learned of a change of its own status", true), ("a consumer has subscribed to the status of the AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusChangeIsNotified.watch : Watch statusChangeIsNotified where read := amfDeeds "status change is notified"

/-- Where an AMF may find a callback URI. -/
def callbackOptions : List CommonDuty := [
  ⟨"takes the callback URI for N1 messages from the NF profile at the NRF", [["the consumer registered the callback URI for N1 messages in its NF profile"]]⟩]

/-- An AMF may take the callback URI for N1 messages from the NRF, when the consumer registered it in its NF profile. -/
abbrev callbackMayComeFromTheNrf : Rule (AmfDeed "callback may come from the nrf") where
  sources := [⟨"29.518", "6.1.5.4.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue callbackOptions
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the callback URI for N1 messages from the NF profile at the NRF", told := [("the consumer registered the callback URI for N1 messages in its NF profile", true)], done := true }
  broken := { nfType := "AMF", deed := "takes the callback URI for N1 messages from the NF profile at the NRF", told := [("the consumer registered the callback URI for N1 messages in its NF profile", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackMayComeFromTheNrf.watch : Watch callbackMayComeFromTheNrf where read := amfDeeds "callback may come from the nrf"

/-- The causes that the notification of a failed transfer may have.
From: 29.518 6.1.5.6.3.1 -/
def failureCauses : List String := ["UE_NOT_RESPONDING", "UE_NOT_REACHABLE_FOR_SESSION", "TEMPORARY_REJECT_REGISTRATION_ONGOING", "TEMPORARY_REJECT_HANDOVER_ONGOING", "REJECTION_DUE_TO_PAGING_RESTRICTION", "AN_NOT_RESPONDING", "FAILURE_CAUSE_UNSPECIFIED"]

/-- The notification of a failed transfer has one of the causes of `failureCauses`: the UE does not respond, or cannot be reached for the session; a registration or a handover is going on; the paging is restricted; the access network does not respond; or a cause that is not specified. -/
abbrev failureNoticeHasOneOfItsCauses : Rule (AmfSent "failure notice has one of its causes") where
  sources := [⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.asksFor [.notifyFailure] && x.byAmf
  demands x := (textAt x.json "cause").any failureCauses.contains
  respected := { sent := commAsk .notifyFailure "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\"}" }
  broken := { sent := commAsk .notifyFailure "{\"cause\":\"ATTEMPTING_TO_REACH_UE\",\"n1n2MsgDataUri\":\"http:\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureNoticeHasOneOfItsCauses.watch : Watch failureNoticeHasOneOfItsCauses where read := amfMessages "failure notice has one of its causes"

end FiveG.Amf
