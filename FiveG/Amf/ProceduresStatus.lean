import FiveG.Amf.ProceduresServices

/-! How network functions follow the status of an AMF, and how an SMF has the AMF assign the identities of EPS bearers (29.518 5.2.2.5 and 5.2.2.6). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## The status of an AMF -/

/-- What each operation is for. -/
def amfStatusOperationsHaveTheirUseCases : List CommonDuty := [
  ⟨"creates a subscription with AMFStatusChangeSubscribe", [["it wants to be notified of the changes in the status of the AMF"]]⟩,
  ⟨"updates its subscription with AMFStatusChangeSubscribe", [["it has a subscription to the status of the AMF", "its subscription data are to change"]]⟩,
  ⟨"removes its subscription with AMFStatusChangeUnSubscribe", [["it has a subscription to the status of the AMF", "it wants no more notifications of the status"]]⟩]
/-- A network function that wants to know of changes in the status of an AMF, as for its planned removal, creates a subscription with AMFStatusChangeSubscribe; it changes the subscription with the same operation, and ends it with AMFStatusChangeUnSubscribe. -/
abbrev amfStatusOperationsHaveTheirUse : Rule (AmfDeed "amf status operations have their use") where
  sources := [⟨"29.518", "5.2.2.5.1.1"⟩, ⟨"29.518", "5.2.2.5.1.2"⟩, ⟨"29.518", "5.2.2.5.1.3"⟩, ⟨"29.518", "5.2.2.5.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue amfStatusOperationsHaveTheirUseCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "creates a subscription with AMFStatusChangeSubscribe", told := [("it wants to be notified of the changes in the status of the AMF", true)], done := true }
  broken := { nfType := "SMF", deed := "removes its subscription with AMFStatusChangeUnSubscribe", told := [("it has a subscription to the status of the AMF", true), ("it wants no more notifications of the status", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStatusOperationsHaveTheirUse.watch : Watch amfStatusOperationsHaveTheirUse where read := amfDeeds "amf status operations have their use"

/-- The operations of this rule. -/
def amfStatusRequestsHaveTheirMethodAndUriOperations : List String := ["AMFStatusChangeSubscribe", "AMFStatusChangeSubscribe, to change a subscription", "AMFStatusChangeUnSubscribe", "AMFStatusChangeNotify"]
/-- A request on the status of an AMF has the method and the URI of its operation (`commRows`): a POST on the collection of subscriptions, a PUT on one of them to replace its data, a DELETE on one of them to end it; a notification is a POST on the URI that the consumer gave. -/
abbrev amfStatusRequestsHaveTheirMethodAndUri : Rule (AmfSent "amf status requests have their method and uri") where
  sources := [⟨"29.518", "5.2.2.5.1.2"⟩, ⟨"29.518", "5.2.2.5.1.3"⟩, ⟨"29.518", "5.2.2.5.2.1"⟩, ⟨"29.518", "5.2.2.5.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isRequest && x.byNf && x.intent.any amfStatusRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "AMFStatusChangeSubscribe" "{\"amfStatusUri\":\"http://smf1.example.com/notify/7\",\"guamiList\":{\"x\":1}}", intent := some "AMFStatusChangeSubscribe" }
  broken := { sent := { procedureAsk "AMFStatusChangeNotify" with request := { (procedureAsk "AMFStatusChangeNotify").request with method := "HEAD" } }, intent := some "AMFStatusChangeNotify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStatusRequestsHaveTheirMethodAndUri.watch : Watch amfStatusRequestsHaveTheirMethodAndUri where read := amfMessages "amf status requests have their method and uri"

/-- What each request has. -/
def amfStatusRequestsHaveTheirContentContents : List ProcedureContent := [
  ⟨"AMFStatusChangeSubscribe", 0, [["the subscription is for certain GUAMIs of the AMF"]], [], [], ["guamiList"], []⟩,
  ⟨"AMFStatusChangeSubscribe", 0, [[]], [], [], ["amfStatusUri"], []⟩,
  ⟨"AMFStatusChangeSubscribe, to change a subscription", 0, [[]], [], [], ["amfStatusUri"], []⟩,
  ⟨"AMFStatusChangeNotify", 0, [[]], [], [], ["amfStatusInfoList", "*", "guamiList"], []⟩,
  ⟨"AMFStatusChangeNotify", 0, [[]], [], [], ["amfStatusInfoList", "*", "statusChange"], []⟩]
/-- A new subscription has the URI for the notification and, unless it is for every GUAMI of the AMF, the GUAMIs in whose status the consumer is interested. The request to change one has the new subscription data. A notification has the GUAMIs and how their status changed. -/
abbrev amfStatusRequestsHaveTheirContent : Rule (AmfSent "amf status requests have their content") where
  sources := [⟨"29.518", "5.2.2.5.1.2"⟩, ⟨"29.518", "5.2.2.5.1.3"⟩, ⟨"29.518", "5.2.2.5.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.byNf && !(x.contents amfStatusRequestsHaveTheirContentContents).isEmpty
  demands x := (x.contents amfStatusRequestsHaveTheirContentContents).all x.contains
  respected := { sent := procedureAsk "AMFStatusChangeSubscribe" "{\"amfStatusUri\":\"http://smf1.example.com/notify/7\",\"guamiList\":{\"x\":1}}", told := [("the subscription is for certain GUAMIs of the AMF", true)] }
  broken := { sent := procedureAsk "AMFStatusChangeNotify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStatusRequestsHaveTheirContent.watch : Watch amfStatusRequestsHaveTheirContent where read := amfMessages "amf status requests have their content"

/-- The request to end a subscription to the status of an AMF, and its answer 204, have no content. -/
abbrev endedStatusSubscriptionHasNoContent : Rule (AmfSent "ended status subscription has no content") where
  sources := [⟨"29.518", "5.2.2.5.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.byNf && (x.isRequest || x.status == 204) && x.procedureIn ["AMFStatusChangeUnSubscribe"]
  demands x := x.sent.body.isEmpty
  respected := { sent := procedureAsk "AMFStatusChangeUnSubscribe" }
  broken := { sent := procedureAnswer "AMFStatusChangeUnSubscribe" 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedStatusSubscriptionHasNoContent.watch : Watch endedStatusSubscriptionHasNoContent where read := amfMessages "ended status subscription has no content"

/-- How it is changed. -/
def statusSubscriptionIsReplacedWholeCases : List CommonDuty := [
  ⟨"replaces all the subscription data by those of the request", [["it accepts a PUT for a subscription to its status"]]⟩]
/-- The AMF replaces the whole data of the subscription by those of the request to change it, and keeps nothing of the earlier ones. -/
abbrev statusSubscriptionIsReplacedWhole : Rule (AmfDeed "status subscription is replaced whole") where
  sources := [⟨"29.518", "5.2.2.5.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue statusSubscriptionIsReplacedWholeCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "replaces all the subscription data by those of the request", told := [("it accepts a PUT for a subscription to its status", true)], done := true }
  broken := { nfType := "AMF", deed := "replaces all the subscription data by those of the request", told := [("it accepts a PUT for a subscription to its status", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusSubscriptionIsReplacedWhole.watch : Watch statusSubscriptionIsReplacedWhole where read := amfDeeds "status subscription is replaced whole"

/-- What the URI means. -/
def consumerIsReadyForTheStatusCases : List CommonDuty := [
  ⟨"accepts notifications at the callback URI of its subscription", [["it has a subscription to the status of the AMF"]]⟩]
/-- A consumer that gave a URI in its subscription is ready to receive the notifications there. -/
abbrev consumerIsReadyForTheStatus : Rule (AmfDeed "consumer is ready for the status") where
  sources := [⟨"29.518", "5.2.2.5.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue consumerIsReadyForTheStatusCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "accepts notifications at the callback URI of its subscription", told := [("it has a subscription to the status of the AMF", true)], done := true }
  broken := { nfType := "SMF", deed := "accepts notifications at the callback URI of its subscription", told := [("it has a subscription to the status of the AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerIsReadyForTheStatus.watch : Watch consumerIsReadyForTheStatus where read := amfDeeds "consumer is ready for the status"

/-- Who is notified. -/
def everySubscriberLearnsTheStatusCases : List CommonDuty := [
  ⟨"notifies the consumer with AMFStatusChangeNotify", [["the status of the AMF has changed for a GUAMI of the subscription", "the consumer has a subscription to the status of the AMF"]]⟩]
/-- When the status of the AMF changes, it notifies each consumer that has subscribed. -/
abbrev everySubscriberLearnsTheStatus : Rule (AmfDeed "every subscriber learns the status") where
  sources := [⟨"29.518", "5.2.2.5.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue everySubscriberLearnsTheStatusCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the consumer with AMFStatusChangeNotify", told := [("the status of the AMF has changed for a GUAMI of the subscription", true), ("the consumer has a subscription to the status of the AMF", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the consumer with AMFStatusChangeNotify", told := [("the status of the AMF has changed for a GUAMI of the subscription", true), ("the consumer has a subscription to the status of the AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everySubscriberLearnsTheStatus.watch : Watch everySubscriberLearnsTheStatus where read := amfDeeds "every subscriber learns the status"

/-- What the answer means. -/
def endedStatusSubscriptionIsRemovedCases : List CommonDuty := [
  ⟨"has removed the subscription", [["it answers 204 to AMFStatusChangeUnSubscribe"]]⟩]
/-- When the AMF answers that it accepts the end of the subscription, it has removed this subscription. -/
abbrev endedStatusSubscriptionIsRemoved : Rule (AmfDeed "ended status subscription is removed") where
  sources := [⟨"29.518", "5.2.2.5.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue endedStatusSubscriptionIsRemovedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "has removed the subscription", told := [("it answers 204 to AMFStatusChangeUnSubscribe", true)], done := true }
  broken := { nfType := "AMF", deed := "has removed the subscription", told := [("it answers 204 to AMFStatusChangeUnSubscribe", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedStatusSubscriptionIsRemoved.watch : Watch endedStatusSubscriptionIsRemoved where read := amfDeeds "ended status subscription is removed"

/-- The GUAMIs in a notification are some that the consumer gave in its subscription, when it gave a list. -/
abbrev statusIsOfAGuamiAskedFor : Rule (AmfSent "status is of aguami asked for") where
  sources := [⟨"29.518", "5.2.2.5.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.procedureIn ["AMFStatusChangeNotify"] && x.procedureBefore.any fun (o, b) => ["AMFStatusChangeSubscribe", "AMFStatusChangeSubscribe, to change a subscription"].contains o && b.has "guamiList"
  demands x := x.procedureBefore.any fun (_, b) => (placesIn ["amfStatusInfoList", "*", "guamiList", "*"] x.json).all fun g => (placesIn ["guamiList", "*"] b).any (sameContent 8 g)
  respected := { sent := procedureAsk "AMFStatusChangeNotify" "{\"amfStatusInfoList\":[{\"guamiList\":[{\"amfId\":\"010041\"}],\"statusChange\":\"AMF_UNAVAILABLE\",\"targetAmfRemoval\":\"a\"}]}", follows := some (commTurn .subscribeStatus "{\"amfStatusUri\":\"http://smf1.example.com/notify/7\",\"guamiList\":[{\"amfId\":\"010041\"}]}" 201 "{}") }
  broken := { sent := procedureAsk "AMFStatusChangeNotify" "{\"amfStatusInfoList\":[{\"guamiList\":[{\"amfId\":\"010042\"}],\"statusChange\":\"AMF_UNAVAILABLE\"}]}", follows := some (commTurn .subscribeStatus "{\"amfStatusUri\":\"http://smf1.example.com/notify/7\",\"guamiList\":[{\"amfId\":\"010041\"}]}" 201 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusIsOfAGuamiAskedFor.watch : Watch statusIsOfAGuamiAskedFor where read := amfMessages "status is of aguami asked for"

/-- When it is named. -/
def targetAmfIsNamedWithoutUdsfContents : List ProcedureContent := [
  ⟨"AMFStatusChangeNotify", 0, [["the network is deployed without UDSF", "a target AMF is to serve the users of the GUAMIs because the AMF is removed"]], [], [], ["amfStatusInfoList", "*", "targetAmfRemoval"], []⟩,
  ⟨"AMFStatusChangeNotify", 0, [["the network is deployed without UDSF", "a target AMF is to serve the users of the GUAMIs because the AMF has failed"]], [], [], ["amfStatusInfoList", "*", "targetAmfFailure"], []⟩]
/-- In a network without UDSF, the notification names the target AMF that is to serve the users of these GUAMIs. -/
abbrev targetAmfIsNamedWithoutUdsf : Rule (AmfSent "target amf is named without udsf") where
  sources := [⟨"29.518", "5.2.2.5.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents targetAmfIsNamedWithoutUdsfContents).isEmpty
  demands x := (x.contents targetAmfIsNamedWithoutUdsfContents).all x.contains
  respected := { sent := procedureAsk "AMFStatusChangeNotify" "{\"amfStatusInfoList\":[{\"guamiList\":{\"x\":1},\"statusChange\":\"AMF_UNAVAILABLE\",\"targetAmfRemoval\":{\"x\":1}}]}", told := [("the network is deployed without UDSF", true), ("a target AMF is to serve the users of the GUAMIs because the AMF is removed", true)] }
  broken := { sent := procedureAsk "AMFStatusChangeNotify", told := [("the network is deployed without UDSF", true), ("a target AMF is to serve the users of the GUAMIs because the AMF has failed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAmfIsNamedWithoutUdsf.watch : Watch targetAmfIsNamedWithoutUdsf where read := amfMessages "target amf is named without udsf"

/-- The codes of success. -/
def amfStatusSuccessHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"AMFStatusChangeSubscribe", [[]], [], [201]⟩,
  ⟨"AMFStatusChangeSubscribe, to change a subscription", [[]], [], [200, 204]⟩,
  ⟨"AMFStatusChangeUnSubscribe", [[]], [], [204]⟩,
  ⟨"AMFStatusChangeNotify", [[]], [], [204]⟩]
/-- A request on the status of an AMF that succeeds is answered with the code of its operation: 201 for a new subscription; 200, or 204, when one is changed; 204 when one is ended and for a notification. -/
abbrev amfStatusSuccessHasItsCode : Rule (AmfSent "amf status success has its code") where
  sources := [⟨"29.518", "5.2.2.5.1.2"⟩, ⟨"29.518", "5.2.2.5.1.3"⟩, ⟨"29.518", "5.2.2.5.2.1"⟩, ⟨"29.518", "5.2.2.5.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.byNf && x.isSuccess && !(x.answers amfStatusSuccessHasItsCodeCodes).isEmpty
  demands x := (x.answers amfStatusSuccessHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "AMFStatusChangeSubscribe" 201 (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "AMFStatusChangeNotify" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStatusSuccessHasItsCode.watch : Watch amfStatusSuccessHasItsCode where read := amfMessages "amf status success has its code"

/-- What each answer has. -/
def amfStatusAnswersHaveTheirContentContents : List ProcedureContent := [
  ⟨"AMFStatusChangeSubscribe", 201, [[]], [], [], ["(header)", "location"], []⟩,
  ⟨"AMFStatusChangeSubscribe, to change a subscription", 200, [[]], [], [], ["amfStatusUri"], []⟩]
/-- The answer 201 to a new subscription has its URI in the Location header, and the answer 200 to a changed one has the data of the subscription as they are now. -/
abbrev amfStatusAnswersHaveTheirContent : Rule (AmfSent "amf status answers have their content") where
  sources := [⟨"29.518", "5.2.2.5.1.2"⟩, ⟨"29.518", "5.2.2.5.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents amfStatusAnswersHaveTheirContentContents).isEmpty
  demands x := (x.contents amfStatusAnswersHaveTheirContentContents).all x.contains
  respected := { sent := procedureAnswer "AMFStatusChangeSubscribe" 201 (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "AMFStatusChangeSubscribe, to change a subscription" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStatusAnswersHaveTheirContent.watch : Watch amfStatusAnswersHaveTheirContent where read := amfMessages "amf status answers have their content"

/-- When this is possible. -/
def wholeReplacementMayHaveNoContentCodes : List ProcedureAnswer := [
  ⟨"AMFStatusChangeSubscribe, to change a subscription", [["the AMF accepts the new subscription data entirely"]], [], [204]⟩]
/-- When the AMF accepts all of the new subscription data as they are in the request, it may answer 204. -/
abbrev wholeReplacementMayHaveNoContent : Rule (AmfSent "whole replacement may have no content") where
  sources := [⟨"29.518", "5.2.2.5.1.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers wholeReplacementMayHaveNoContentCodes).isEmpty
  demands x := (x.answers wholeReplacementMayHaveNoContentCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "AMFStatusChangeSubscribe, to change a subscription" 204, told := [("the AMF accepts the new subscription data entirely", true)] }
  broken := { sent := procedureAnswer "AMFStatusChangeSubscribe, to change a subscription" 200 "{\"amfStatusUri\":\"http://smf1.example.com/notify/7\"}", told := [("the AMF accepts the new subscription data entirely", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wholeReplacementMayHaveNoContent.watch : Watch wholeReplacementMayHaveNoContent where read := amfMessages "whole replacement may have no content"

/-- When 204 is not possible. -/
def partialReplacementIsShownCodes : List ProcedureAnswer := [
  ⟨"AMFStatusChangeSubscribe, to change a subscription", [["the AMF does not accept the new subscription data entirely"]], [], [200]⟩]
/-- When the AMF does not accept the new subscription data as they are, but changes the subscription, it answers 200. -/
abbrev partialReplacementIsShown : Rule (AmfSent "partial replacement is shown") where
  sources := [⟨"29.518", "5.2.2.5.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers partialReplacementIsShownCodes).isEmpty
  demands x := (x.answers partialReplacementIsShownCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "AMFStatusChangeSubscribe, to change a subscription" 200 "{\"amfStatusUri\":\"http://smf1.example.com/notify/7\"}", told := [("the AMF does not accept the new subscription data entirely", true)] }
  broken := { sent := procedureAnswer "AMFStatusChangeSubscribe, to change a subscription" 204, told := [("the AMF does not accept the new subscription data entirely", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialReplacementIsShown.watch : Watch partialReplacementIsShown where read := amfMessages "partial replacement is shown"

/-- The codes and the application errors, from the tables of 6.1.3.6, 6.1.3.7 and 6.1.5.2. -/
def amfStatusFailures : List ProcedureFailure := [
  commFailureRow .subscribeStatus,
  commFailureRow .replaceStatus,
  commFailureRow .unsubscribeStatus,
  commFailureRow .notifyStatus]
/-- A request on the status of an AMF that fails or is redirected is answered with a code that the table of its operation lists (`amfStatusFailures`), or with an error code that 29.500 makes mandatory for the method. -/
abbrev failedStatusRequestHasAListedCode : Rule (AmfSent "failed status request has alisted code") where
  sources := [⟨"29.518", "5.2.2.5.1.2"⟩, ⟨"29.518", "5.2.2.5.1.3"⟩, ⟨"29.518", "5.2.2.5.2.1"⟩, ⟨"29.518", "5.2.2.5.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.byNf && !(x.failures amfStatusFailures).isEmpty
  demands x := (x.failures amfStatusFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "AMFStatusChangeSubscribe" 403 "{\"cause\":\"UNSPECIFIED\"}" }
  broken := { sent := procedureAnswer "AMFStatusChangeNotify" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedStatusRequestHasAListedCode.watch : Watch failedStatusRequestHasAListedCode where read := amfMessages "failed status request has alisted code"

/-- An answer 4xx or 5xx has problem details. With a code for which the table has application errors, their cause is one of these, or one that 29.500 has for the code. -/
abbrev failedStatusRequestIsExplained : Rule (AmfSent "failed status request is explained") where
  sources := [⟨"29.518", "5.2.2.5.1.2"⟩, ⟨"29.518", "5.2.2.5.1.3"⟩, ⟨"29.518", "5.2.2.5.2.1"⟩, ⟨"29.518", "5.2.2.5.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.byNf && 400 ≤ x.status && !(x.failures amfStatusFailures).isEmpty
  demands x := (x.failures amfStatusFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "AMFStatusChangeSubscribe" 403 "{\"cause\":\"UNSPECIFIED\"}" }
  broken := { sent := procedureAnswer "AMFStatusChangeNotify" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedStatusRequestIsExplained.watch : Watch failedStatusRequestIsExplained where read := amfMessages "failed status request is explained"

/-! ## When identities are assigned -/

/-- The procedures in which an SMF asks the AMF for the identities of EPS bearers, or returns them, as `about` names them. -/
def bearerProcedures : List String := ["establishment of a PDU session asked for by the UE, without roaming or with local breakout", "establishment of a PDU session asked for by the UE, home routed: initial request or existing PDU session", "modification of a PDU session, without roaming or with local breakout", "modification of a PDU session, home routed",
  "service request of the UE that moves PDU sessions from untrusted non-3GPP access to 3GPP access", "modification of a PDU session by the network, to release an identity of a QoS flow"]

/-- In the procedures of `bearerProcedures`, an SMF that needs an identity for an EPS bearer mapped from a QoS flow, or that gives one back, has the AMF do it with EBIAssignment. -/
abbrev bearerIdentitiesComeFromTheAmf : Rule (AmfDeed "bearer identities come from the amf") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.deed == "invokes EBIAssignment" && bearerProcedures.contains x.about && x.holds ["EPS bearer identities are to be assigned or released for QoS flows of the PDU session"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes EBIAssignment", about := "modification of a PDU session, home routed", told := [("EPS bearer identities are to be assigned or released for QoS flows of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "invokes EBIAssignment", about := "modification of a PDU session by the network, to release an identity of a QoS flow", told := [("EPS bearer identities are to be assigned or released for QoS flows of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerIdentitiesComeFromTheAmf.watch : Watch bearerIdentitiesComeFromTheAmf where read := amfDeeds "bearer identities come from the amf"

/-- The cases without an identity. -/
def bearerIdentitiesHaveTheirFlowsCases : List CommonDuty := [
  ⟨"asks for an EPS bearer identity for the QoS flow", [["the PDU session is of SSC mode 2 or 3"], ["the PDU session goes over 3GPP access and its interworking with EPS does not use N26"], ["the PDU session is a single access one over non-3GPP access"], ["the PDU session is an MA PDU session that does not support interworking with EPS over N26"], ["the PDU session is an MA PDU session", "the QoS flow is only allowed over non-3GPP access"]]⟩]
/-- Identities of EPS bearers are not asked for outside their cases. A PDU session of SSC mode 2 or 3 has none; nor has one whose interworking with EPS does not use N26, one of non-3GPP access, or a QoS flow of an MA PDU session that is only allowed over non-3GPP access. -/
abbrev bearerIdentitiesHaveTheirFlows : Rule (AmfDeed "bearer identities have their flows") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue bearerIdentitiesHaveTheirFlowsCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "asks for an EPS bearer identity for the QoS flow", told := [("the PDU session is of SSC mode 2 or 3", true)], done := false }
  broken := { nfType := "SMF", deed := "asks for an EPS bearer identity for the QoS flow", told := [("the PDU session is of SSC mode 2 or 3", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerIdentitiesHaveTheirFlows.watch : Watch bearerIdentitiesHaveTheirFlows where read := amfDeeds "bearer identities have their flows"

/-- When the mapping changes. -/
def changedPriorityIsToldToTheAmfCases : List CommonDuty := [
  ⟨"asks to update the mapping of the EPS bearer identity and the ARP with EBIAssignment", [["the ARP of a QoS flow with an EPS bearer identity has changed", "the PDU session is being modified by the network", "the AMF supports the feature EAEA"]]⟩]
/-- When the ARP of a QoS flow that has an identity already changes in a modification of the PDU session by the network, and the AMF supports the feature EAEA, the SMF has the AMF update the mapping with EBIAssignment. -/
abbrev changedPriorityIsToldToTheAmf : Rule (AmfDeed "changed priority is told to the amf") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue changedPriorityIsToldToTheAmfCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks to update the mapping of the EPS bearer identity and the ARP with EBIAssignment", told := [("the ARP of a QoS flow with an EPS bearer identity has changed", true), ("the PDU session is being modified by the network", true), ("the AMF supports the feature EAEA", true)], done := true }
  broken := { nfType := "SMF", deed := "asks to update the mapping of the EPS bearer identity and the ARP with EBIAssignment", told := [("the ARP of a QoS flow with an EPS bearer identity has changed", true), ("the PDU session is being modified by the network", true), ("the AMF supports the feature EAEA", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedPriorityIsToldToTheAmf.watch : Watch changedPriorityIsToldToTheAmf where read := amfDeeds "changed priority is told to the amf"

/-- When it is not asked for. -/
def mappingUpdateNeedsItsFeatureCases : List CommonDuty := [
  ⟨"asks to update the mapping of the EPS bearer identity and the ARP with EBIAssignment", [["the AMF does not support the feature EAEA"]]⟩]
/-- The SMF does not ask for such an update when the AMF does not support EAEA. -/
abbrev mappingUpdateNeedsItsFeature : Rule (AmfDeed "mapping update needs its feature") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue mappingUpdateNeedsItsFeatureCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "asks to update the mapping of the EPS bearer identity and the ARP with EBIAssignment", told := [("the AMF does not support the feature EAEA", true)], done := false }
  broken := { nfType := "SMF", deed := "asks to update the mapping of the EPS bearer identity and the ARP with EBIAssignment", told := [("the AMF does not support the feature EAEA", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingUpdateNeedsItsFeature.watch : Watch mappingUpdateNeedsItsFeature where read := amfDeeds "mapping update needs its feature"

/-! ## The request and its answer -/

/-- The operations of this rule. -/
def bearerRequestHasItsMethodAndUriOperations : List String := ["EBIAssignment"]
/-- EBIAssignment is a POST on the custom operation `assign-ebi` of the context of the UE. -/
abbrev bearerRequestHasItsMethodAndUri : Rule (AmfSent "bearer request has its method and uri") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && x.intent.any bearerRequestHasItsMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "EBIAssignment" "{\"pduSessionId\":5,\"arpList\":{\"x\":1}}", intent := some "EBIAssignment" }
  broken := { sent := { procedureAsk "EBIAssignment" with request := { (procedureAsk "EBIAssignment").request with method := "HEAD" } }, intent := some "EBIAssignment" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerRequestHasItsMethodAndUri.watch : Watch bearerRequestHasItsMethodAndUri where read := amfMessages "bearer request has its method and uri"

/-- In the URI of EBIAssignment the UE has its SUPI or its PEI. -/
abbrev bearerRequestNamesTheUe : Rule (AmfSent "bearer request names the ue") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.invokes ["EBIAssignment"] && (ueContextIdIn x.request.path).isSome
  demands x := (ueKindOf x).any ["SUPI", "PEI"].contains
  respected := { sent := procedureAsk "EBIAssignment" "{\"pduSessionId\":5,\"arpList\":[{}]}" }
  broken := { sent := procedureAsk "EBIAssignment" "{\"pduSessionId\":5,\"arpList\":[{}]}" (ids := ["5g-guti-12345010000a1b2c3d4"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerRequestNamesTheUe.watch : Watch bearerRequestNamesTheUe where read := amfMessages "bearer request names the ue"

/-- What the request has. -/
def bearerRequestHasItsContentContents : List ProcedureContent := [
  ⟨"EBIAssignment", 0, [[]], [], [], ["pduSessionId"], []⟩,
  ⟨"EBIAssignment", 0, [["the request is to have EPS bearer identities assigned"]], [], [], ["arpList"], []⟩,
  ⟨"EBIAssignment", 0, [["the request is to update the mapping of an EPS bearer identity and its ARP"]], [], [], ["modifiedEbiList"], []⟩]
/-- The request has the identity of the PDU session. To have identities assigned it has the list of ARPs, and to update the mapping of an identity that is there already, `modifiedEbiList`. -/
abbrev bearerRequestHasItsContent : Rule (AmfSent "bearer request has its content") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents bearerRequestHasItsContentContents).isEmpty
  demands x := (x.contents bearerRequestHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "EBIAssignment" "{\"pduSessionId\":5,\"arpList\":{\"x\":1}}", told := [("the request is to have EPS bearer identities assigned", true)] }
  broken := { sent := procedureAsk "EBIAssignment", told := [("the request is to update the mapping of an EPS bearer identity and its ARP", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerRequestHasItsContent.watch : Watch bearerRequestHasItsContent where read := amfMessages "bearer request has its content"

/-- What the AMF does. -/
def bearerIdentitiesAreAssignedCases : List CommonDuty := [
  ⟨"assigns an EPS bearer identity to each ARP of the list", [["it accepts an EBIAssignment request with a list of ARPs", "enough EPS bearer identities are available"]]⟩,
  ⟨"releases the EPS bearer identities in releasedEbiList", [["the request has releasedEbiList"]]⟩,
  ⟨"handles releasedEbiList before it assigns EPS bearer identities", [["the request has releasedEbiList", "the request has a list of ARPs"]]⟩,
  ⟨"stores the pairs of EPS bearer identity and ARP for the PDU session", [["the request has modifiedEbiList"]]⟩]
/-- For a request with a list of ARPs the AMF assigns an identity to each of them, if there are enough. It releases the identities in `releasedEbiList`, and does this before it assigns new ones. It stores for the PDU session the pairs of identity and ARP in `modifiedEbiList`. -/
abbrev bearerIdentitiesAreAssigned : Rule (AmfDeed "bearer identities are assigned") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue bearerIdentitiesAreAssignedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "assigns an EPS bearer identity to each ARP of the list", told := [("it accepts an EBIAssignment request with a list of ARPs", true), ("enough EPS bearer identities are available", true)], done := true }
  broken := { nfType := "AMF", deed := "stores the pairs of EPS bearer identity and ARP for the PDU session", told := [("the request has modifiedEbiList", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerIdentitiesAreAssigned.watch : Watch bearerIdentitiesAreAssigned where read := amfDeeds "bearer identities are assigned"

/-- What the AMF may do. -/
def scarceBearerIdentitiesMayBeTakenBackCases : List CommonDuty := [
  ⟨"revokes EPS bearer identities that are already assigned", [["it accepts an EBIAssignment request with a list of ARPs", "not enough EPS bearer identities are available"]]⟩,
  ⟨"assigns only a part of the EPS bearer identities asked for", [["it accepts an EBIAssignment request with a list of ARPs", "not enough EPS bearer identities are available"]]⟩]
/-- When there are not enough identities, the AMF may take back some that it had assigned, by the ARPs and the S-NSSAI of the PDU session, by the identities in the context of the UE and by its local policies. It may also assign only a part of what was asked for, such as when PDU sessions with a higher ARP hold the others. -/
abbrev scarceBearerIdentitiesMayBeTakenBack : Rule (AmfDeed "scarce bearer identities may be taken back") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue scarceBearerIdentitiesMayBeTakenBackCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "revokes EPS bearer identities that are already assigned", told := [("it accepts an EBIAssignment request with a list of ARPs", true), ("not enough EPS bearer identities are available", true)], done := true }
  broken := { nfType := "AMF", deed := "assigns only a part of the EPS bearer identities asked for", told := [("it accepts an EBIAssignment request with a list of ARPs", true), ("not enough EPS bearer identities are available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scarceBearerIdentitiesMayBeTakenBack.watch : Watch scarceBearerIdentitiesMayBeTakenBack where read := amfDeeds "scarce bearer identities may be taken back"

/-- When none is taken back. -/
def bearerIdentitiesAreNotTakenBackInVainCases : List CommonDuty := [
  ⟨"revokes EPS bearer identities that are already assigned", [["it accepts an EBIAssignment request with a list of ARPs", "enough EPS bearer identities are available"]]⟩]
/-- The AMF does not take back an identity that it assigned when there are enough of them for the request. -/
abbrev bearerIdentitiesAreNotTakenBackInVain : Rule (AmfDeed "bearer identities are not taken back in vain") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue bearerIdentitiesAreNotTakenBackInVainCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "revokes EPS bearer identities that are already assigned", told := [("it accepts an EBIAssignment request with a list of ARPs", true), ("enough EPS bearer identities are available", true)], done := false }
  broken := { nfType := "AMF", deed := "revokes EPS bearer identities that are already assigned", told := [("it accepts an EBIAssignment request with a list of ARPs", true), ("enough EPS bearer identities are available", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerIdentitiesAreNotTakenBackInVain.watch : Watch bearerIdentitiesAreNotTakenBackInVain where read := amfDeeds "bearer identities are not taken back in vain"

/-- The code of success. -/
def bearerAnswerHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"EBIAssignment", [[]], [], [200]⟩]
/-- The AMF answers 200 when it assigned all or a part of the identities, released those of the request, or updated their mapping. -/
abbrev bearerAnswerHasItsCode : Rule (AmfSent "bearer answer has its code") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers bearerAnswerHasItsCodeCodes).isEmpty
  demands x := (x.answers bearerAnswerHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "EBIAssignment" 200 "{\"pduSessionId\":5,\"assignedEbiList\":{\"x\":1}}" }
  broken := { sent := procedureAnswer "EBIAssignment" 204 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerAnswerHasItsCode.watch : Watch bearerAnswerHasItsCode where read := amfMessages "bearer answer has its code"

/-- What the answer has. -/
def bearerAnswerHasItsListsContents : List ProcedureContent := [
  ⟨"EBIAssignment", 200, [["all or a part of the EPS bearer identities are assigned"]], [], [], ["assignedEbiList"], []⟩,
  ⟨"EBIAssignment", 200, [["all or a part of the EPS bearer identities are assigned", "the AMF has no EPS bearer identity for some ARPs"]], [], [], ["failedArpList"], []⟩,
  ⟨"EBIAssignment", 200, [["all or a part of the EPS bearer identities are assigned", "EPS bearer identities of the PDU session were revoked"]], [], [], ["releasedEbiList"], []⟩,
  ⟨"EBIAssignment", 200, [[]], [], [(["releasedEbiList"], "")], ["releasedEbiList"], []⟩,
  ⟨"EBIAssignment", 200, [[]], [], [(["modifiedEbiList"], "")], ["modifiedEbiList"], []⟩]
/-- The answer has the mapping of the identities that were assigned, the ARPs for which there was none, the identities of this PDU session that were taken back, the identities that were released as the request asked, and those whose ARP was updated. -/
abbrev bearerAnswerHasItsLists : Rule (AmfSent "bearer answer has its lists") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents bearerAnswerHasItsListsContents).isEmpty
  demands x := (x.contents bearerAnswerHasItsListsContents).all x.contains
  respected := { sent := procedureAnswer "EBIAssignment" 200 "{\"pduSessionId\":5,\"assignedEbiList\":{\"x\":1}}", told := [("all or a part of the EPS bearer identities are assigned", true)] }
  broken := { sent := procedureAnswer "EBIAssignment" 200 (asked := "{\"modifiedEbiList\":{\"x\":1}}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerAnswerHasItsLists.watch : Watch bearerAnswerHasItsLists where read := amfMessages "bearer answer has its lists"

/-- How the two lists are read. -/
def releasedAndAssignedMeansReassignedCases : List CommonDuty := [
  ⟨"takes the EPS bearer identity as released and assigned again", [["the identity is in releasedEbiList and in assignedEbiList of the answer"]]⟩]
/-- When an identity stands both among those released and among those assigned, the consumer takes it as released and assigned again. -/
abbrev releasedAndAssignedMeansReassigned : Rule (AmfDeed "released and assigned means reassigned") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue releasedAndAssignedMeansReassignedCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the EPS bearer identity as released and assigned again", told := [("the identity is in releasedEbiList and in assignedEbiList of the answer", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the EPS bearer identity as released and assigned again", told := [("the identity is in releasedEbiList and in assignedEbiList of the answer", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedAndAssignedMeansReassigned.watch : Watch releasedAndAssignedMeansReassigned where read := amfDeeds "released and assigned means reassigned"

/-- The codes and the application errors, from the table of 6.1.3.2.4.3.2. -/
def bearerFailures : List ProcedureFailure := [
  commFailureRow .assignEbi "error"]
/-- An assignment that fails or is redirected is answered with a code that the table of the operation lists (`bearerFailures`), or with an error code that 29.500 makes mandatory for a POST. -/
abbrev failedBearerRequestHasAListedCode : Rule (AmfSent "failed bearer request has alisted code") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures bearerFailures).isEmpty
  demands x := (x.failures bearerFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "EBIAssignment" 403 "{\"error\":{\"cause\":\"EBI_EXHAUSTED\"}}" }
  broken := { sent := procedureAnswer "EBIAssignment" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedBearerRequestHasAListedCode.watch : Watch failedBearerRequestHasAListedCode where read := amfMessages "failed bearer request has alisted code"

/-- An answer 4xx or 5xx has the problem details in `error` of an AssignEbiError. With a code for which the table has application errors, their cause is one of these, or one that 29.500 has for the code. -/
abbrev failedBearerRequestIsExplained : Rule (AmfSent "failed bearer request is explained") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && !(x.failures bearerFailures).isEmpty
  demands x := (x.failures bearerFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "EBIAssignment" 403 "{\"error\":{\"cause\":\"EBI_EXHAUSTED\"}}" }
  broken := { sent := procedureAnswer "EBIAssignment" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedBearerRequestIsExplained.watch : Watch failedBearerRequestIsExplained where read := amfMessages "failed bearer request is explained"

/-- The answer 4xx or 5xx has in `failureDetails` the identity of the PDU session and the ARPs for which there was no identity. -/
abbrev failedAssignmentListsItsArps : Rule (AmfSent "failed assignment lists its arps") where
  sources := [⟨"29.518", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && x.asked (["arpList"], "") && x.procedureIn ["EBIAssignment"]
  demands x := x.shows (["failureDetails", "pduSessionId"], "") && x.shows (["failureDetails", "failedArpList"], "")
  respected := { sent := procedureAnswer "EBIAssignment" 403 "{\"error\":{\"cause\":\"EBI_EXHAUSTED\"},\"failureDetails\":{\"pduSessionId\":5,\"failedArpList\":[{}]}}" (asked := "{\"pduSessionId\":5,\"arpList\":[{}]}") }
  broken := { sent := procedureAnswer "EBIAssignment" 403 "{\"error\":{\"cause\":\"EBI_EXHAUSTED\"}}" (asked := "{\"pduSessionId\":5,\"arpList\":[{}]}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedAssignmentListsItsArps.watch : Watch failedAssignmentListsItsArps where read := amfMessages "failed assignment lists its arps"

end FiveG.Amf
