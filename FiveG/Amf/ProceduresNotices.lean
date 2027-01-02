import FiveG.Amf.ProceduresServices

/-! How the AMF passes on the N1 messages of a UE and the N2 information about it to the network functions that want them: the general case, and what each procedure adds (29.518 5.2.2.3.5 and 5.2.2.3.6). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## In all the procedures -/

/-- The procedures in which the AMF passes on N1 messages of the UE with N1MessageNotify, as `about` names them. -/
def n1NoticeProcedures : List String := ["registration with AMF re-allocation", "UE assisted and UE based positioning", "LCS event report", "event reporting in RRC inactive state", "LCS cancel location", "LCS periodic-triggered invoke", "delivery of UE policies",
  "policies asked for by the UE", "procedures of a PRU", "SL-MT-LR with an LMF", "SL-MT-LR for periodic or triggered location events", "5GC-MT-LR with sidelink positioning", "user plane connection between UE and LMF"]
/-- The procedures in which the AMF notifies N2 information about a UE with N2InfoNotify. -/
def n2NoticeProcedures : List String := ["N2 handover between NG-RAN nodes", "network assisted positioning", "planned removal of an AMF with UDSF"]

/-- In the procedures of `n1NoticeProcedures` the AMF passes on with N1MessageNotify the N1 message that the UE sent for another network function, and in those of `n2NoticeProcedures` it passes on with N2InfoNotify the N2 information that this function subscribed to or is to receive. -/
abbrev messagesArePassedOnInTheirProcedures : Rule (AmfDeed "messages are passed on in their procedures") where
  sources := [⟨"29.518", "5.2.2.3.5.1"⟩, ⟨"29.518", "5.2.2.3.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && (x.deed == "passes on the N1 message with N1MessageNotify" && n1NoticeProcedures.contains x.about && x.holds ["the UE sent an N1 message for another network function"] || x.deed == "notifies the N2 information with N2InfoNotify" && n2NoticeProcedures.contains x.about && x.holds ["there is N2 information for another network function"])
  demands x := x.done
  respected := { nfType := "AMF", deed := "passes on the N1 message with N1MessageNotify", about := "LCS event report", told := [("the UE sent an N1 message for another network function", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the N2 information with N2InfoNotify", about := "network assisted positioning", told := [("there is N2 information for another network function", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesArePassedOnInTheirProcedures.watch : Watch messagesArePassedOnInTheirProcedures where read := amfDeeds "messages are passed on in their procedures"

/-- The operations of this rule. -/
def messageNoticesAreSentToTheirUriOperations : List String := ["N1MessageNotify", "N2InfoNotify"]
/-- A notification of an N1 message or of N2 information is a POST on the URI that the consumer gave for it with N1N2MessageSubscribe or, for a handover, with CreateUEContext. -/
abbrev messageNoticesAreSentToTheirUri : Rule (AmfSent "message notices are sent to their uri") where
  sources := [⟨"29.518", "5.2.2.3.5.1"⟩, ⟨"29.518", "5.2.2.3.6.1"⟩, ⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isRequest && x.byNf && x.intent.any messageNoticesAreSentToTheirUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1}}}", intent := some "N1MessageNotify" }
  broken := { sent := { procedureAsk "N2InfoNotify" with request := { (procedureAsk "N2InfoNotify").request with method := "HEAD" } }, intent := some "N2InfoNotify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageNoticesAreSentToTheirUri.watch : Watch messageNoticesAreSentToTheirUri where read := amfMessages "message notices are sent to their uri"

/-- What each has. -/
def messageNoticesHaveTheirContentContents : List ProcedureContent := [
  ⟨"N1MessageNotify", 0, [[]], [], [], ["n1MessageContainer", "n1MessageContent"], []⟩,
  ⟨"N2InfoNotify", 0, [[]], [], [], ["n2NotifySubscriptionId"], []⟩,
  ⟨"N2InfoNotify", 0, [["the notification does not tell that a handover is completed"]], [], [], ["n2InfoContainer"], []⟩]
/-- The notification of an N1 message has the message that was subscribed to (N1MessageNotification), and that of N2 information the identity of the subscription (N2InformationNotification) and, outside a handover, the N2 information that was subscribed to. -/
abbrev messageNoticesHaveTheirContent : Rule (AmfSent "message notices have their content") where
  sources := [⟨"29.518", "5.2.2.3.5.1"⟩, ⟨"29.518", "5.2.2.3.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents messageNoticesHaveTheirContentContents).isEmpty
  demands x := (x.contents messageNoticesHaveTheirContentContents).all x.contains
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1}}}" }
  broken := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\"}", told := [("the notification does not tell that a handover is completed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageNoticesHaveTheirContent.watch : Watch messageNoticesHaveTheirContent where read := amfMessages "message notices have their content"

/-- The consumer that accepts a notification answers 204. Only when it has information to return for N2 information does it answer 200: in a handover, the source AMF returns the secondary RAT usage data. -/
abbrev messageNoticesAreAcknowledged : Rule (AmfSent "message notices are acknowledged") where
  sources := [⟨"29.518", "5.2.2.3.5.1"⟩, ⟨"29.518", "5.2.2.3.6.1"⟩, ⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.replies ["N1MessageNotify", "N2InfoNotify"] && x.isSuccess
  demands x := x.status == 204 || x.status == 200 && x.procedureIn ["N2InfoNotify"] && x.shows (["secRatDataUsageList"], "")
  respected := { sent := procedureAnswer "N1MessageNotify" 204 (asked := "{\"n1MessageContainer\":{}}") }
  broken := { sent := procedureAnswer "N1MessageNotify" 200 "{}" (asked := "{\"n1MessageContainer\":{}}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageNoticesAreAcknowledged.watch : Watch messageNoticesAreAcknowledged where read := amfMessages "message notices are acknowledged"

/-- The answer 204 to a notification has no content. -/
abbrev acknowledgedNoticeHasNoContent : Rule (AmfSent "acknowledged notice has no content") where
  sources := [⟨"29.518", "5.2.2.3.5.1"⟩, ⟨"29.518", "5.2.2.3.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isSuccess && x.status != 200 && x.procedureIn messageNoticesAreSentToTheirUriOperations
  demands x := x.sent.body.isEmpty
  respected := { sent := procedureAnswer "N1MessageNotify" 204 }
  broken := { sent := procedureAnswer "N2InfoNotify" 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgedNoticeHasNoContent.watch : Watch acknowledgedNoticeHasNoContent where read := amfMessages "acknowledged notice has no content"

/-- The codes, from the tables of 6.1.5.4.3.1 and 6.1.5.5.3.1. -/
def messageNoticeFailures : List ProcedureFailure := [
  commFailureRow .notifyN1,
  commFailureRow .notifyN2]
/-- A notification of an N1 message or of N2 information that fails or is redirected is answered with a code that its table lists (`messageNoticeFailures`), or with an error code that 29.500 makes mandatory for a POST. -/
abbrev refusedMessageNoticeHasAListedCode : Rule (AmfSent "refused message notice has alisted code") where
  sources := [⟨"29.518", "5.2.2.3.5.1"⟩, ⟨"29.518", "5.2.2.3.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.failures messageNoticeFailures).isEmpty
  demands x := (x.failures messageNoticeFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "N1MessageNotify" 403 "{\"cause\":\"MODIFICATION_NOT_ALLOWED\"}" }
  broken := { sent := procedureAnswer "N2InfoNotify" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedMessageNoticeHasAListedCode.watch : Watch refusedMessageNoticeHasAListedCode where read := amfMessages "refused message notice has alisted code"

/-- An answer 4xx or 5xx to such a notification has problem details. The tables name no application error of their own, so that only an error of 29.500 for the code can be the cause, where one is given. -/
abbrev refusedMessageNoticeIsExplained : Rule (AmfSent "refused message notice is explained") where
  sources := [⟨"29.518", "5.2.2.3.5.1"⟩, ⟨"29.518", "5.2.2.3.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && 400 ≤ x.status && !(x.failures messageNoticeFailures).isEmpty
  demands x := (x.failures messageNoticeFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "N1MessageNotify" 403 "{\"cause\":\"MODIFICATION_NOT_ALLOWED\"}" }
  broken := { sent := procedureAnswer "N2InfoNotify" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedMessageNoticeIsExplained.watch : Watch refusedMessageNoticeIsExplained where read := amfMessages "refused message notice is explained"

/-! ## When the AMF has no URI for the notification -/

/-- The default notification subscriptions from which the AMF takes a URI: the procedure, the type of the notification and the class of the message. -/
def defaultNoticeClasses : List (String × String × String) := [("registration with AMF re-allocation", "N1_MESSAGE", "5GMM"), ("UE assisted and UE based positioning", "N1_MESSAGE", "LPP"), ("location services", "N1_MESSAGE", "LCS"), ("procedures of a PRU", "N1_MESSAGE", "LCS"),
  ("network assisted positioning", "N2_INFORMATION", "NRPPa"), ("planned removal of an AMF with UDSF", "N2_INFORMATION", "RAN")]

/-- When the AMF has no URI for its notification, it takes it from the default notification subscription in the profile of the consumer at the NRF, with the type of notification and the class of message of the procedure (`defaultNoticeClasses`): `N1_MESSAGE` with 5GMM when the registration goes to another AMF, where this is always the way, with LPP for positioning, with LCS for the location services and for a PRU; `N2_INFORMATION` with NRPPa for positioning by the network, and with RAN for the planned removal of an AMF. `about`: the procedure; `known`: the type and the class that the AMF uses. -/
abbrev noticeUriComesFromTheNrf : Rule (AmfDeed "notice uri comes from the nrf") where
  sources := [⟨"29.518", "5.2.2.3.5.2"⟩, ⟨"29.518", "5.2.2.3.5.3"⟩, ⟨"29.518", "5.2.2.3.5.5"⟩, ⟨"29.518", "5.2.2.3.5.7"⟩, ⟨"29.518", "5.2.2.3.6.3"⟩, ⟨"29.518", "5.2.2.3.6.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.deed == "fetches the notification URI from a default notification subscription at the NRF" && (defaultNoticeClasses.any (·.1 == x.about)) && (x.about == "registration with AMF re-allocation" || x.holds ["it has no notification URI of the consumer"])
  demands x := x.done && defaultNoticeClasses.any fun c => c.1 == x.about && x.knows "notification type" == [c.2.1] && x.knows "message class" == [c.2.2]
  respected := { nfType := "AMF", deed := "fetches the notification URI from a default notification subscription at the NRF", about := "network assisted positioning", told := [("it has no notification URI of the consumer", true)], known := [("notification type", "N2_INFORMATION"), ("message class", "NRPPa")], done := true }
  broken := { nfType := "AMF", deed := "fetches the notification URI from a default notification subscription at the NRF", about := "procedures of a PRU", told := [("it has no notification URI of the consumer", true)], known := [("notification type", "N1_MESSAGE"), ("message class", "LPP")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noticeUriComesFromTheNrf.watch : Watch noticeUriComesFromTheNrf where read := amfDeeds "notice uri comes from the nrf"

/-- How each consumer is found. -/
def consumerIsFoundForTheNoticeCases : List CommonDuty := [
  ⟨"retrieves the NF profile from the NRF with the NF instance identity received in N1N2MessageTransfer", [["the message belongs to UE assisted or UE based positioning", "it has no notification URI of the consumer"], ["the message belongs to the location services", "it has no notification URI of the consumer"], ["the N2 information belongs to network assisted positioning", "it has no notification URI of the consumer"]]⟩,
  ⟨"identifies the service instance of the consumer", [["the message belongs to UE assisted or UE based positioning", "it has no notification URI of the consumer", "a service instance identity was received in N1N2MessageTransfer"], ["the message belongs to the location services", "it has no notification URI of the consumer", "a service instance identity was received in N1N2MessageTransfer"], ["the N2 information belongs to network assisted positioning", "it has no notification URI of the consumer", "a service instance identity was received in N1N2MessageTransfer"]]⟩,
  ⟨"selects the LMF and retrieves its NF profile from the NRF", [["the message comes from a PRU", "it has no notification URI of the consumer"]]⟩,
  ⟨"discovers the target AMF at the NRF", [["the registration goes to another AMF"], ["it forwards uplink N2 signalling in its planned removal with UDSF", "it has no notification URI of the consumer"]]⟩]
/-- How the AMF finds the consumer whose URI it lacks. For positioning and the location services it gets the profile of the consumer, such as an LMF, from the NRF with the NF instance identity that came with the transfer of messages, and the service instance if its identity came too. For a PRU it selects the LMF and gets its profile from the NRF. When the registration goes to another AMF, and when an AMF is to be removed, it discovers this AMF at the NRF. -/
abbrev consumerIsFoundForTheNotice : Rule (AmfDeed "consumer is found for the notice") where
  sources := [⟨"29.518", "5.2.2.3.5.2"⟩, ⟨"29.518", "5.2.2.3.5.3"⟩, ⟨"29.518", "5.2.2.3.5.5"⟩, ⟨"29.518", "5.2.2.3.5.7"⟩, ⟨"29.518", "5.2.2.3.6.3"⟩, ⟨"29.518", "5.2.2.3.6.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue consumerIsFoundForTheNoticeCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "retrieves the NF profile from the NRF with the NF instance identity received in N1N2MessageTransfer", told := [("the message belongs to UE assisted or UE based positioning", true), ("it has no notification URI of the consumer", true)], done := true }
  broken := { nfType := "AMF", deed := "discovers the target AMF at the NRF", told := [("the registration goes to another AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerIsFoundForTheNotice.watch : Watch consumerIsFoundForTheNotice where read := amfDeeds "consumer is found for the notice"

/-! ## N1 messages -/

/-- What this notification has. -/
def reroutedRegistrationHasItsContextContents : List ProcedureContent := [
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF"]], [], [], ["n1MessageContainer", "n1MessageContent"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF"]], [], [], ["registrationCtxtContainer", "anN2ApId"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF"]], [], [], ["registrationCtxtContainer", "initialAmfName"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF"]], [], [], ["registrationCtxtContainer", "ueContext", "supi"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF"]], [], [], ["registrationCtxtContainer", "ueContext", "mmContextList"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF", "the RAN gave the user location"]], [], [], ["registrationCtxtContainer", "userLocation"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF", "the RAN gave the cause of the RRC establishment"]], [], [], ["registrationCtxtContainer", "rrcEstCause"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF", "the RAN asked for the UE context"]], [], [], ["registrationCtxtContainer", "ueContextRequest"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF", "slicing is used, and it has the allowed NSSAI"]], [], [], ["registrationCtxtContainer", "allowedNssai"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF", "slicing is used, and it has the partially allowed NSSAI"]], [], [], ["registrationCtxtContainer", "ueContext", "mmContextList", "*", "partiallyAllowedNssai"], []⟩,
  ⟨"N1MessageNotify", 0, [["the initial AMF passes the registration on to the target AMF", "slicing is used, and it has the identities of the slice instances of the allowed NSSAI"]], [], [], ["registrationCtxtContainer", "allowedNssai", "allowedSnssaiList", "*", "nsiInformationList"], []⟩]
/-- When the registration goes to another AMF, the notification has the N1 message, and in the registration context: the NGAP identity of the UE at the RAN and the name of the initial AMF; the user location, the cause of the RRC establishment and the request for the UE context, as the RAN gave them; the context of the UE with its SUPI and its MM context; and, if slicing is used and the initial AMF has them, the allowed NSSAI with its slice instances, and the partially allowed NSSAI. -/
abbrev reroutedRegistrationHasItsContext : Rule (AmfSent "rerouted registration has its context") where
  sources := [⟨"29.518", "5.2.2.3.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents reroutedRegistrationHasItsContextContents).isEmpty
  demands x := (x.contents reroutedRegistrationHasItsContextContents).all x.contains
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1}},\"registrationCtxtContainer\":{\"ranNodeId\":{\"x\":1},\"anN2ApId\":{\"x\":1},\"initialAmfName\":{\"x\":1},\"ueContext\":{\"supi\":{\"x\":1},\"mmContextList\":{\"x\":1}}}}", told := [("the initial AMF passes the registration on to the target AMF", true)] }
  broken := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1}}}", told := [("the initial AMF passes the registration on to the target AMF", true), ("slicing is used, and it has the identities of the slice instances of the allowed NSSAI", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reroutedRegistrationHasItsContext.watch : Watch reroutedRegistrationHasItsContext where read := amfMessages "rerouted registration has its context"

/-- When the registration goes to another AMF, the notification also tells which RAN node it is: with its identity, or with the IPv4 or IPv6 address that it has for N2. -/
abbrev reroutedRegistrationNamesTheRan : Rule (AmfSent "rerouted registration names the ran") where
  sources := [⟨"29.518", "5.2.2.3.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.is "the initial AMF passes the registration on to the target AMF" && x.procedureIn ["N1MessageNotify"]
  demands x := ["ranNodeId", "anN2IPv4Addr", "anN2IPv6Addr"].any fun n => x.shows (["registrationCtxtContainer", n], "")
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"contentId\":\"m\"}},\"registrationCtxtContainer\":{\"anN2ApId\":4,\"initialAmfName\":\"a\",\"ranNodeId\":{},\"ueContext\":{\"supi\":\"imsi-123450000000001\",\"mmContextList\":[{}]}}}", told := [("the initial AMF passes the registration on to the target AMF", true)] }
  broken := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{},\"registrationCtxtContainer\":{\"anN2ApId\":4}}", told := [("the initial AMF passes the registration on to the target AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reroutedRegistrationNamesTheRan.watch : Watch reroutedRegistrationNamesTheRan where read := amfMessages "rerouted registration names the ran"

/-- Which message is sent. -/
def reroutedRegistrationIsInTheClearCases : List CommonDuty := [
  ⟨"sends the complete Registration Request in clear text", [["the initial AMF passes the registration on to the target AMF", "the UE has a valid NAS security context"]]⟩,
  ⟨"sends the Registration Request from the NAS message container of the Security Mode Complete", [["the initial AMF passes the registration on to the target AMF", "the UE has no valid NAS security context"]]⟩]
/-- The N1 message that goes to the other AMF is the complete registration request in clear text if the UE has a valid NAS security context; otherwise it is the one from the NAS message container of the Security Mode Complete. -/
abbrev reroutedRegistrationIsInTheClear : Rule (AmfDeed "rerouted registration is in the clear") where
  sources := [⟨"29.518", "5.2.2.3.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue reroutedRegistrationIsInTheClearCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the complete Registration Request in clear text", told := [("the initial AMF passes the registration on to the target AMF", true), ("the UE has a valid NAS security context", true)], done := true }
  broken := { nfType := "AMF", deed := "sends the Registration Request from the NAS message container of the Security Mode Complete", told := [("the initial AMF passes the registration on to the target AMF", true), ("the UE has no valid NAS security context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reroutedRegistrationIsInTheClear.watch : Watch reroutedRegistrationIsInTheClear where read := amfDeeds "rerouted registration is in the clear"

/-- What these notifications have. -/
def locationNoticesHaveTheirCorrelationContents : List ProcedureContent := [
  ⟨"N1MessageNotify", 0, [["the notification is for UE assisted or UE based positioning"]], [], [], ["n1MessageContainer", "n1MessageContent"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for UE assisted or UE based positioning"]], [], [], ["n1MessageContainer", "n1MessageClass"], ["LPP"]⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for UE assisted or UE based positioning"]], [], [], ["lcsCorrelationId"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for the location services"]], [], [], ["n1MessageContainer", "n1MessageContent"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for the location services"]], [], [], ["n1MessageContainer", "n1MessageClass"], ["LCS"]⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for the location services"]], [], [], ["lcsCorrelationId"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for the location services", "the control plane CIoT 5GS optimisation is used"]], [], [], ["cIoT5GSOptimisation"], ["true"]⟩]
/-- The notification to an LMF for positioning or for the location services has the N1 message of the UE, of the class LPP or LCS, and the LCS correlation identity. For the location services it also says that the control plane optimisation for CIoT is used when it is. -/
abbrev locationNoticesHaveTheirCorrelation : Rule (AmfSent "location notices have their correlation") where
  sources := [⟨"29.518", "5.2.2.3.5.3"⟩, ⟨"29.518", "5.2.2.3.5.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents locationNoticesHaveTheirCorrelationContents).isEmpty
  demands x := (x.contents locationNoticesHaveTheirCorrelationContents).all x.contains
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1},\"n1MessageClass\":\"LPP\"},\"lcsCorrelationId\":{\"x\":1}}", told := [("the notification is for UE assisted or UE based positioning", true)] }
  broken := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1}}}", told := [("the notification is for the location services", true), ("the control plane CIoT 5GS optimisation is used", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationNoticesHaveTheirCorrelation.watch : Watch locationNoticesHaveTheirCorrelation where read := amfMessages "location notices have their correlation"

/-- Where the cell stands. -/
def locationNoticeMayNameTheCellContents : List ProcedureContent := [
  ⟨"N1MessageNotify", 0, [["the notification is for the location services", "the identity of the serving cell is available"]], [], [], ["ecgi"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for the location services", "the identity of the serving cell is available"]], [], [], ["ncgi"], []⟩]
/-- The notification for the location services may have the identity of the serving cell, of E-UTRA or of NR, when it is available. -/
abbrev locationNoticeMayNameTheCell : Rule (AmfSent "location notice may name the cell") where
  sources := [⟨"29.518", "5.2.2.3.5.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents locationNoticeMayNameTheCellContents).isEmpty
  demands x := (x.contents locationNoticeMayNameTheCellContents).any x.contains
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1},\"n1MessageClass\":\"LCS\"},\"lcsCorrelationId\":{\"x\":1},\"ecgi\":{\"x\":1},\"ncgi\":{\"x\":1}}", told := [("the notification is for the location services", true), ("the identity of the serving cell is available", true)] }
  broken := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1}}}", told := [("the notification is for the location services", true), ("the identity of the serving cell is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationNoticeMayNameTheCell.watch : Watch locationNoticeMayNameTheCell where read := amfMessages "location notice may name the cell"

/-- What this notification has. -/
def uePolicyMessagesGoToThePcfContents : List ProcedureContent := [
  ⟨"N1MessageNotify", 0, [["the notification is for the delivery of UE policies"], ["the notification is for policies that the UE asked for"]], [], [], ["n1MessageContainer", "n1MessageContent"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for the delivery of UE policies"], ["the notification is for policies that the UE asked for"]], [], [], ["n1MessageContainer", "n1MessageClass"], ["UPDP"]⟩]
/-- When the UE answers the delivery of its policies, or asks for policies, the notification to the PCF that subscribed has the message of the class UPDP. -/
abbrev uePolicyMessagesGoToThePcf : Rule (AmfSent "ue policy messages go to the pcf") where
  sources := [⟨"29.518", "5.2.2.3.5.4"⟩, ⟨"29.518", "5.2.2.3.5.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents uePolicyMessagesGoToThePcfContents).isEmpty
  demands x := (x.contents uePolicyMessagesGoToThePcfContents).all x.contains
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1},\"n1MessageClass\":\"UPDP\"}}", told := [("the notification is for the delivery of UE policies", true)] }
  broken := { sent := procedureAsk "N1MessageNotify", told := [("the notification is for the delivery of UE policies", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uePolicyMessagesGoToThePcf.watch : Watch uePolicyMessagesGoToThePcf where read := amfMessages "ue policy messages go to the pcf"

/-- Who is notified. -/
def locationAndPolicyMessagesReachTheirFunctionCases : List CommonDuty := [
  ⟨"notifies the LMF with N1MessageNotify", [["it received an N1 positioning message from the UE"], ["it received an N1 LCS message from the UE"], ["it received an N1 PRU message from the PRU"], ["it received an N1 message of the class UPP-CM from the UE"]]⟩,
  ⟨"notifies the PCF with N1MessageNotify", [["it received an N1 message of the class UPDP from the UE", "the PCF subscribed to these messages"]]⟩]
/-- The AMF notifies the LMF of the messages for positioning, for the location services, of a PRU and of the class UPP-CM, and the PCF that subscribed of those of the class UPDP. -/
abbrev locationAndPolicyMessagesReachTheirFunction : Rule (AmfDeed "location and policy messages reach their function") where
  sources := [⟨"29.518", "5.2.2.3.5.3"⟩, ⟨"29.518", "5.2.2.3.5.4"⟩, ⟨"29.518", "5.2.2.3.5.5"⟩, ⟨"29.518", "5.2.2.3.5.6"⟩, ⟨"29.518", "5.2.2.3.5.7"⟩, ⟨"29.518", "5.2.2.3.5.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue locationAndPolicyMessagesReachTheirFunctionCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the LMF with N1MessageNotify", told := [("it received an N1 positioning message from the UE", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the PCF with N1MessageNotify", told := [("it received an N1 message of the class UPDP from the UE", true), ("the PCF subscribed to these messages", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationAndPolicyMessagesReachTheirFunction.watch : Watch locationAndPolicyMessagesReachTheirFunction where read := amfDeeds "location and policy messages reach their function"

/-- What this notification has. -/
def pruNoticesHaveWhatIsKnownContents : List ProcedureContent := [
  ⟨"N1MessageNotify", 0, [["the notification is for a PRU", "the N1 message of the PRU is available"]], [], [], ["n1MessageContainer", "n1MessageContent"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for a PRU", "the PRU subscription indication is available"]], [], [], ["pruInd"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for a PRU", "the TAI of the PRU is available"]], [], [], ["tai"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for a PRU", "a correlation identity is available"]], [], [], ["lcsCorrelationId"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification is for a PRU", "the SUPI of the PRU is available"]], [], [], ["supi"], []⟩]
/-- In the association and the disassociation of a PRU, the notification to the LMF has, each if it is available: the N1 message, the indication that the PRU is subscribed, its tracking area, the correlation identity and its SUPI. -/
abbrev pruNoticesHaveWhatIsKnown : Rule (AmfSent "pru notices have what is known") where
  sources := [⟨"29.518", "5.2.2.3.5.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents pruNoticesHaveWhatIsKnownContents).isEmpty
  demands x := (x.contents pruNoticesHaveWhatIsKnownContents).all x.contains
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1}}}", told := [("the notification is for a PRU", true), ("the N1 message of the PRU is available", true)] }
  broken := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1}}}", told := [("the notification is for a PRU", true), ("the SUPI of the PRU is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pruNoticesHaveWhatIsKnown.watch : Watch pruNoticesHaveWhatIsKnown where read := amfMessages "pru notices have what is known"

/-- In these procedures the notification has the identity of the cell of the PRU, of E-UTRA or of NR, if it is available. -/
abbrev pruNoticeNamesTheCell : Rule (AmfSent "pru notice names the cell") where
  sources := [⟨"29.518", "5.2.2.3.5.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.holds [["the notification is for a PRU", "the cell identity of the PRU is available"]] && x.procedureIn ["N1MessageNotify"]
  demands x := x.shows (["ncgi"], "") || x.shows (["ecgi"], "")
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"contentId\":\"m\"}},\"ncgi\":{}}", told := [("the notification is for a PRU", true), ("the cell identity of the PRU is available", true)] }
  broken := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{}}", told := [("the notification is for a PRU", true), ("the cell identity of the PRU is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pruNoticeNamesTheCell.watch : Watch pruNoticeNamesTheCell where read := amfMessages "pru notice names the cell"

/-- What follows each notification. -/
def userPlaneConnectionFollowsTheLmfCases : List CommonDuty := [
  ⟨"creates the LCS user plane context in the UE context and stores the LMF instance identity in it", [["the LMF notified that the LCS user plane connection is established"]]⟩,
  ⟨"releases the LCS user plane context of this LMF from the UE context", [["the LMF notified that the LCS user plane connection is released"]]⟩]
/-- The AMF follows what the LMF notifies of the user plane connection for location services. When it was established, the AMF creates a context for it in the context of the UE and stores the instance identity of the LMF there. When it was released, the AMF releases the context that belongs to this LMF. -/
abbrev userPlaneConnectionFollowsTheLmf : Rule (AmfDeed "user plane connection follows the lmf") where
  sources := [⟨"29.518", "5.2.2.3.5.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue userPlaneConnectionFollowsTheLmfCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "creates the LCS user plane context in the UE context and stores the LMF instance identity in it", told := [("the LMF notified that the LCS user plane connection is established", true)], done := true }
  broken := { nfType := "AMF", deed := "releases the LCS user plane context of this LMF from the UE context", told := [("the LMF notified that the LCS user plane connection is released", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userPlaneConnectionFollowsTheLmf.watch : Watch userPlaneConnectionFollowsTheLmf where read := amfDeeds "user plane connection follows the lmf"

/-! ## N2 information -/

/-- When it notifies. -/
def completedHandoverIsNotifiedCases : List CommonDuty := [
  ⟨"notifies the source AMF with N2InfoNotify", [["it is the target AMF of an N2 handover", "the handover has succeeded at the target side"]]⟩]
/-- When the handover has succeeded at the target side, the target AMF tells this to the source AMF with N2InfoNotify. -/
abbrev completedHandoverIsNotified : Rule (AmfDeed "completed handover is notified") where
  sources := [⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue completedHandoverIsNotifiedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the source AMF with N2InfoNotify", told := [("it is the target AMF of an N2 handover", true), ("the handover has succeeded at the target side", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the source AMF with N2InfoNotify", told := [("it is the target AMF of an N2 handover", true), ("the handover has succeeded at the target side", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completedHandoverIsNotified.watch : Watch completedHandoverIsNotified where read := amfDeeds "completed handover is notified"

/-- Where the URI stands. -/
def handoverAsksForItsNoticeContents : List ProcedureContent := [
  ⟨"CreateUEContext", 0, [[]], [], [], ["n2NotifyUri"], []⟩]
/-- In a handover to another AMF, CreateUEContext has the URI for the notification of N2 information. -/
abbrev handoverAsksForItsNotice : Rule (AmfSent "handover asks for its notice") where
  sources := [⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents handoverAsksForItsNoticeContents).isEmpty
  demands x := (x.contents handoverAsksForItsNoticeContents).all x.contains
  respected := { sent := procedureAsk "CreateUEContext" "{\"n2NotifyUri\":{\"x\":1}}" }
  broken := { sent := procedureAsk "CreateUEContext" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverAsksForItsNotice.watch : Watch handoverAsksForItsNotice where read := amfMessages "handover asks for its notice"

/-- What this notification has. -/
def completedHandoverHasItsContentContents : List ProcedureContent := [
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed"]], [], [], ["notifyReason"], ["HANDOVER_COMPLETED"]⟩,
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed", "the I-SMF or the V-SMF of a PDU session was changed"]], [], [], ["smfChangeInfoList", "*", "pduSessionIdList"], []⟩,
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed", "the I-SMF or the V-SMF of a PDU session was changed"]], [], [], ["smfChangeInfoList", "*", "smfChangeInd"], ["CHANGED"]⟩,
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed", "the I-SMF or the V-SMF of a PDU session was removed"]], [], [], ["smfChangeInfoList", "*", "pduSessionIdList"], []⟩,
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed", "the I-SMF or the V-SMF of a PDU session was removed"]], [], [], ["smfChangeInfoList", "*", "smfChangeInd"], ["REMOVED"]⟩,
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed", "the handover is a DAPS handover, and the Handover Notify of the target NG-RAN node had this indication"]], [], [], ["notifySourceNgRan"], ["true"]⟩,
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed", "PDU sessions have slices that are no longer available"]], [], [], ["toReleaseSessionList"], []⟩,
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed", "PDU sessions cannot continue between the two networks"]], [], [], ["toReleaseSessionInfo", "*", "releaseSessionList"], []⟩,
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed", "PDU sessions cannot continue between the two networks"]], [], [], ["toReleaseSessionInfo", "*", "releaseCause"], []⟩]
/-- The notification of a completed handover has the reason `HANDOVER_COMPLETED`. For each PDU session whose I-SMF or V-SMF was changed or removed, `smfChangeInfoList` has its identity with `CHANGED` or `REMOVED`. `notifySourceNgRan` is true in a DAPS handover whose Handover Notify from the target NG-RAN node had this indication. The PDU sessions whose slices are no longer available stand in `toReleaseSessionList`, and those that cannot go on between the two networks in `toReleaseSessionInfo`, with the cause of their release. -/
abbrev completedHandoverHasItsContent : Rule (AmfSent "completed handover has its content") where
  sources := [⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents completedHandoverHasItsContentContents).isEmpty
  demands x := (x.contents completedHandoverHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\",\"notifyReason\":\"HANDOVER_COMPLETED\"}", told := [("the notification tells that the handover is completed", true)] }
  broken := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\"}", told := [("the notification tells that the handover is completed", true), ("PDU sessions cannot continue between the two networks", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completedHandoverHasItsContent.watch : Watch completedHandoverHasItsContent where read := amfMessages "completed handover has its content"

/-- What it leaves out. -/
def completedHandoverHasNoContainerContents : List ProcedureContent := [
  ⟨"N2InfoNotify", 0, [["the notification tells that the handover is completed"]], [], [], ["n2InfoContainer"], []⟩,
  ⟨"N2InfoNotify", 0, [[]], [(["notifyReason"], "HANDOVER_COMPLETED")], [], ["n2InfoContainer"], []⟩]
/-- The notification of a completed handover has no `n2InfoContainer`. -/
abbrev completedHandoverHasNoContainer : Rule (AmfSent "completed handover has no container") where
  sources := [⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents completedHandoverHasNoContainerContents).isEmpty
  demands x := (x.contents completedHandoverHasNoContainerContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\",\"notifyReason\":\"HANDOVER_COMPLETED\"}", told := [("the notification tells that the handover is completed", true)] }
  broken := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\",\"notifyReason\":\"HANDOVER_COMPLETED\",\"n2InfoContainer\":{\"x\":1}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completedHandoverHasNoContainer.watch : Watch completedHandoverHasNoContainer where read := amfMessages "completed handover has no container"

/-- In the notification of a completed handover, `n2NotifySubscriptionId` is the identity with which the source AMF named the context of the UE when it created it. -/
abbrev completedHandoverNamesTheContext : Rule (AmfSent "completed handover names the context") where
  sources := [⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.shows (["notifyReason"], "HANDOVER_COMPLETED") && x.procedureIn ["N2InfoNotify"] && (x.follows.bind fun t => ueContextIdIn t.request.path).isSome
  demands x := (x.follows.bind fun t => ueContextIdIn t.request.path).any fun i => x.shows (["n2NotifySubscriptionId"], i)
  respected := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\",\"notifyReason\":\"HANDOVER_COMPLETED\"}", follows := some (commTurn .createContext "{\"n2NotifyUri\":\"http://smf1.example.com/notify/7\"}" 201 "{}") }
  broken := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"notifyReason\":\"HANDOVER_COMPLETED\"}", follows := some (commTurn .createContext "{\"n2NotifyUri\":\"http://smf1.example.com/notify/7\"}" 201 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completedHandoverNamesTheContext.watch : Watch completedHandoverNamesTheContext where read := amfMessages "completed handover names the context"

/-- What the source AMF does. -/
def sourceEndsItsPartOfTheHandoverCases : List CommonDuty := [
  ⟨"releases the PDU sessions in toReleaseSessionList and toReleaseSessionInfo", [["it received the notification that the handover is completed"]]⟩,
  ⟨"releases the SM context at the I-SMF or V-SMF only", [["it received the notification that the handover is completed", "the PDU session is in smfChangeInfoList, with CHANGED or REMOVED"]]⟩,
  ⟨"removes the individual UE context", [["it received the notification that the handover is completed", "no timer supervises the release"]]⟩,
  ⟨"sends HANDOVER SUCCESS to the source NG-RAN", [["it received the notification that the handover is completed", "notifySourceNgRan was true"]]⟩]
/-- After the notification of a completed handover, the source AMF releases the PDU sessions in `toReleaseSessionList` and in `toReleaseSessionInfo`; releases the SM context at the I-SMF or V-SMF alone for each PDU session of `smfChangeInfoList`; removes the context of the UE, unless a timer of its own still keeps it; and sends HANDOVER SUCCESS to the source NG-RAN when `notifySourceNgRan` was true. -/
abbrev sourceEndsItsPartOfTheHandover : Rule (AmfDeed "source ends its part of the handover") where
  sources := [⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue sourceEndsItsPartOfTheHandoverCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "releases the PDU sessions in toReleaseSessionList and toReleaseSessionInfo", told := [("it received the notification that the handover is completed", true)], done := true }
  broken := { nfType := "AMF", deed := "sends HANDOVER SUCCESS to the source NG-RAN", told := [("it received the notification that the handover is completed", true), ("notifySourceNgRan was true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceEndsItsPartOfTheHandover.watch : Watch sourceEndsItsPartOfTheHandover where read := amfDeeds "source ends its part of the handover"

/-- What the timer allows. -/
def handedOverContextMayStayAWhileCases : List CommonDuty := [
  ⟨"starts a timer to supervise the release of the UE context", [["it received the notification that the handover is completed"]]⟩,
  ⟨"keeps the individual UE context", [["it received the notification that the handover is completed", "the timer that supervises the release is running"]]⟩]
/-- The source AMF may start a timer that supervises the release of the context, and keep the context until it expires. -/
abbrev handedOverContextMayStayAWhile : Rule (AmfDeed "handed over context may stay awhile") where
  sources := [⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue handedOverContextMayStayAWhileCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "starts a timer to supervise the release of the UE context", told := [("it received the notification that the handover is completed", true)], done := true }
  broken := { nfType := "AMF", deed := "keeps the individual UE context", told := [("it received the notification that the handover is completed", true), ("the timer that supervises the release is running", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handedOverContextMayStayAWhile.watch : Watch handedOverContextMayStayAWhile where read := amfDeeds "handed over context may stay awhile"

/-- When the source AMF has buffered secondary RAT usage data from the source NG-RAN, its answer to the notification of a completed handover is 200 and has these data. -/
abbrev secondaryRatUsageIsReturned : Rule (AmfSent "secondary rat usage is returned") where
  sources := [⟨"29.518", "5.2.2.3.6.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.replies ["N2InfoNotify"] && x.isSuccess && x.is "the source AMF has buffered secondary RAT usage data of PDU sessions from the source NG-RAN"
  demands x := x.status == 200 && x.shows (["secRatDataUsageList"], "")
  respected := { sent := procedureAnswer "N2InfoNotify" 200 "{\"secRatDataUsageList\":[{\"pduSessionId\":5}]}" (asked := "{\"n2NotifySubscriptionId\":\"s7\"}"), told := [("the source AMF has buffered secondary RAT usage data of PDU sessions from the source NG-RAN", true)] }
  broken := { sent := procedureAnswer "N2InfoNotify" 204 (asked := "{\"n2NotifySubscriptionId\":\"s7\"}"), told := [("the source AMF has buffered secondary RAT usage data of PDU sessions from the source NG-RAN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondaryRatUsageIsReturned.watch : Watch secondaryRatUsageIsReturned where read := amfMessages "secondary rat usage is returned"

/-- What this notification has. -/
def positioningInformationHasItsCorrelationContents : List ProcedureContent := [
  ⟨"N2InfoNotify", 0, [["the notification is for network assisted positioning"]], [], [], ["n2InfoContainer", "n2InformationClass"], ["NRPPa"]⟩,
  ⟨"N2InfoNotify", 0, [["the notification is for network assisted positioning"]], [], [], ["n2InfoContainer", "nrppaInfo"], []⟩,
  ⟨"N2InfoNotify", 0, [["the notification is for network assisted positioning"]], [], [], ["lcsCorrelationId"], []⟩]
/-- For positioning by the network, the notification has N2 information of the class NRPPa and the LCS correlation identity. -/
abbrev positioningInformationHasItsCorrelation : Rule (AmfSent "positioning information has its correlation") where
  sources := [⟨"29.518", "5.2.2.3.6.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents positioningInformationHasItsCorrelationContents).isEmpty
  demands x := (x.contents positioningInformationHasItsCorrelationContents).all x.contains
  respected := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\",\"n2InfoContainer\":{\"n2InformationClass\":\"NRPPa\",\"nrppaInfo\":{\"x\":1}},\"lcsCorrelationId\":{\"x\":1}}", told := [("the notification is for network assisted positioning", true)] }
  broken := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\"}", told := [("the notification is for network assisted positioning", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationHasItsCorrelation.watch : Watch positioningInformationHasItsCorrelation where read := amfMessages "positioning information has its correlation"

/-- Who is notified. -/
def positioningAndRemovalReachTheirFunctionCases : List CommonDuty := [
  ⟨"notifies the LMF with N2InfoNotify", [["it received positioning parameters in an NRPPa message from the access network"]]⟩,
  ⟨"forwards the uplink N2 signalling to the target AMF with N2InfoNotify", [["its removal is planned and a UDSF is deployed", "it received uplink N2 signalling for a UE that the target AMF serves"]]⟩]
/-- The AMF notifies the LMF of the NRPPa messages of the access network for positioning, and in its planned removal with UDSF it forwards uplink N2 signalling to the target AMF. -/
abbrev positioningAndRemovalReachTheirFunction : Rule (AmfDeed "positioning and removal reach their function") where
  sources := [⟨"29.518", "5.2.2.3.6.3"⟩, ⟨"29.518", "5.2.2.3.6.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue positioningAndRemovalReachTheirFunctionCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the LMF with N2InfoNotify", told := [("it received positioning parameters in an NRPPa message from the access network", true)], done := true }
  broken := { nfType := "AMF", deed := "forwards the uplink N2 signalling to the target AMF with N2InfoNotify", told := [("its removal is planned and a UDSF is deployed", true), ("it received uplink N2 signalling for a UE that the target AMF serves", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAndRemovalReachTheirFunction.watch : Watch positioningAndRemovalReachTheirFunction where read := amfDeeds "positioning and removal reach their function"

/-- What this notification has. -/
def forwardedSignallingHasItsContentContents : List ProcedureContent := [
  ⟨"N2InfoNotify", 0, [["the initial AMF forwards uplink N2 signalling in its planned removal with UDSF"]], [], [], ["n2InfoContainer", "n2InformationClass"], ["RAN"]⟩,
  ⟨"N2InfoNotify", 0, [["the initial AMF forwards uplink N2 signalling in its planned removal with UDSF"]], [], [], ["n2InfoContainer", "ranInfo", "n2InfoContent"], []⟩,
  ⟨"N2InfoNotify", 0, [["the initial AMF forwards uplink N2 signalling in its planned removal with UDSF"]], [], [], ["initialAmfName"], []⟩]
/-- In the planned removal of an AMF with UDSF, the notification has N2 information of the class RAN with the N2 message, and the name of the initial AMF. -/
abbrev forwardedSignallingHasItsContent : Rule (AmfSent "forwarded signalling has its content") where
  sources := [⟨"29.518", "5.2.2.3.6.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents forwardedSignallingHasItsContentContents).isEmpty
  demands x := (x.contents forwardedSignallingHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\",\"ranNodeId\":{\"x\":1},\"n2InfoContainer\":{\"n2InformationClass\":\"RAN\",\"ranInfo\":{\"n2InfoContent\":{\"x\":1}}},\"initialAmfName\":{\"x\":1}}", told := [("the initial AMF forwards uplink N2 signalling in its planned removal with UDSF", true)] }
  broken := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"imsi-123450000000001\"}", told := [("the initial AMF forwards uplink N2 signalling in its planned removal with UDSF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardedSignallingHasItsContent.watch : Watch forwardedSignallingHasItsContent where read := amfMessages "forwarded signalling has its content"

/-- In this notification the RAN node is told by its identity, or by the IPv4 or IPv6 address that it has for N2. -/
abbrev forwardedSignallingNamesTheRan : Rule (AmfSent "forwarded signalling names the ran") where
  sources := [⟨"29.518", "5.2.2.3.6.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.is "the initial AMF forwards uplink N2 signalling in its planned removal with UDSF" && x.procedureIn ["N2InfoNotify"]
  demands x := ["ranNodeId", "anN2IPv4Addr", "anN2IPv6Addr"].any fun n => x.shows ([n], "")
  respected := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"RAN\",\"ranInfo\":{\"n2InfoContent\":{\"ngapData\":{}}}},\"initialAmfName\":\"a\",\"anN2IPv4Addr\":\"192.0.2.1\"}", told := [("the initial AMF forwards uplink N2 signalling in its planned removal with UDSF", true)] }
  broken := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\"}", told := [("the initial AMF forwards uplink N2 signalling in its planned removal with UDSF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardedSignallingNamesTheRan.watch : Watch forwardedSignallingNamesTheRan where read := amfMessages "forwarded signalling names the ran"

end FiveG.Amf
