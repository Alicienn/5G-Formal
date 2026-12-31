import FiveG.Sbi.Routing

/-! Communication that the server initiates: subscriptions, notifications and what an intermediate NF does with them (29.500 6.2). -/
namespace FiveG.Sbi
open FiveG.Http (lower)

/-! ## Where notifications go -/

/-- The host and port of a URI. -/
def authorityInUri (uri : String) : String := let afterScheme := (uri.toList.drop ((uri.toList.takeWhile (· != '/')).length + 2)); String.ofList (afterScheme.takeWhile fun c => !['/', '?', '#'].contains c)
def notifying (authority : String) (facts : List SbiFact) : SbiSent :=
  let facts := [.callback "Nudm_SDM_Notification" 2] ++ facts
  { sender := aUdm, next := some anAmf, request := { aPost with headers := [("host", authority), ("content-type", "application/json")] }, asked := facts, facts := facts }

/-- A notification is delivered at the HTTP endpoint that is the authority of the callback URI. It is not judged when it goes through an SCP or a SEPP, nor when the consumer has changed and the producer has replaced the authority. -/
abbrev notificationGoesToTheCallbackUri : Rule (About "callback URI") where
  sources := [⟨"29.500", "6.2.1"⟩, ⟨"29.510", "5.2.2.6.1"⟩, ⟨"29.510", "5.2.2.6.2"⟩, ⟨"29.510", "5.2.2.6.3"⟩, ⟨"29.510", "5.2.2.6.4"⟩, ⟨"29.510", "5.3.2.5"⟩, ⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.5.2.1"⟩, ⟨"29.531", "6.2.5.2.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sent.isCallbackRequest = true ∧ x.sent.originates = true ∧ x.known "callback URI" ≠ [] ∧ isIndirect x.sent.facts = false ∧ x.sent.nextIs .sepp = false ∧ ¬ x.is .uriReplaced = true
  demands x := ∃ u ∈ x.known "callback URI", sameText (authorityOf x) (authorityInUri u) = true
  respected := { sent := notifying "amf1.example.com:8080" [.known "callback URI" "https://amf1.example.com:8080/notify/7"] }
  broken := { sent := notifying "amf2.example.com" [.known "callback URI" "https://amf1.example.com/notify/7"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationGoesToTheCallbackUri.watch : Watch notificationGoesToTheCallbackUri where read := about "callback URI"

/-! ## 3gpp-Sbi-Consumer-Info -/

/-- The elements of 3gpp-Sbi-Consumer-Info in the message, one for each service. -/
def consumerInfos (x : About "3gpp-sbi-consumer-info") : List (List Parameter) := bindingsIn x.sent.headers "3gpp-sbi-consumer-info"
/-- Those that the intermediate NF received from the consumer. -/
def receivedInfos (x : About "3gpp-sbi-consumer-info") : List (List Parameter) := (x.known "received Consumer-Info").flatMap elementsOf
def subscribes (x : About "3gpp-sbi-consumer-info") : Bool := x.sent.isServiceRequest && x.sent.facts.contains .createsSubscription
def ownInfos (x : About "3gpp-sbi-consumer-info") : List (List Parameter) := (consumerInfos x).filter fun e => !(receivedInfos x).contains e
/-- The major version in a path, such as 2 in `/namf-evts/v2/subscriptions`. -/
def versionInPath (path : List String) : Option Nat := path.findSome? fun s => match s.toList with | 'v' :: d => if d.isEmpty then none else decimalNumber d | _ => none
/-- The versions that the consumer and the intermediate NF both support. -/
def commonVersions (x : About "3gpp-sbi-consumer-info") : List Nat := ((x.known "API version of the intermediate NF").filter fun v => (x.known "API version of the consumer").isEmpty || (x.known "API version of the consumer").contains v).filterMap fun v => decimalNumber v.toList
def nefInfo : String := "service=namf-evts; apiversion=(1 2); supportedfeatures=2A; acceptencoding=\"gzip\"; intraplmncallbackroot=\"https://nef.in.example.com\"; interplmncallbackroot=\"https://nef.example.com\""
/-- A subscription at `v2` of the target, with these elements of 3gpp-Sbi-Consumer-Info. -/
def subscribing (sender : SbiNode) (infos : List String) (facts : List SbiFact) (version : String := "v2") : SbiSent :=
  let facts := [.createsSubscription] ++ facts
  { sender := sender, next := some anAmf, request := { aPost with path := ["namf-evts", version, "subscriptions"], headers := [("host", "amf1.example.com"), ("content-type", "application/json")] ++ infos.map (("3gpp-sbi-consumer-info", ·)) }, asked := facts, facts := facts }

/-- A consumer that subscribes at an intermediate NF to events that the target NF may report directly may include 3gpp-Sbi-Consumer-Info, to indicate the API versions, the features and the accepted encodings that it supports. -/
abbrev consumerInfoMayBeGiven : Rule (About "3gpp-sbi-consumer-info") where
  sources := [⟨"29.500", "6.2.2"⟩, ⟨"29.500", "6.6.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := subscribes x = true ∧ x.is .viaIntermediateNf = true
  demands x := ∃ e ∈ consumerInfos x, ["apiversion", "supportedfeatures", "acceptencoding"].any (has e) = true
  respected := { sent := subscribing { nfType := "NEF" } [nefInfo] [.holds .viaIntermediateNf true] }
  broken := { sent := subscribing { nfType := "NEF" } [] [.holds .viaIntermediateNf true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerInfoMayBeGiven.watch : Watch consumerInfoMayBeGiven where read := about "3gpp-sbi-consumer-info"

/-- The consumer may also give, for each service, the callback roots to receive notifications inside its PLMN and between PLMNs: intraPlmnCallbackRoot and interPlmnCallbackRoot. -/
abbrev callbackRootsMayBeGiven : Rule (About "3gpp-sbi-consumer-info") where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := subscribes x = true ∧ x.is .viaIntermediateNf = true
  demands x := ∃ e ∈ consumerInfos x, has e "intraplmncallbackroot" = true ∨ has e "interplmncallbackroot" = true
  respected := { sent := subscribing { nfType := "NEF" } [nefInfo] [.holds .viaIntermediateNf true] }
  broken := { sent := subscribing { nfType := "NEF" } ["service=namf-evts; apiversion=(2)"] [.holds .viaIntermediateNf true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackRootsMayBeGiven.watch : Watch callbackRootsMayBeGiven where read := about "3gpp-sbi-consumer-info"

/-- When it subscribes at the target NF, the intermediate NF includes all the 3gpp-Sbi-Consumer-Info headers that it received. -/
abbrev consumerInfoIsPassedOn : Rule (About "3gpp-sbi-consumer-info") where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := subscribes x = true ∧ x.is .isIntermediateNf = true ∧ receivedInfos x ≠ []
  demands x := ∀ e ∈ receivedInfos x, e ∈ consumerInfos x
  respected := { sent := subscribing aUdm [nefInfo] [.holds .isIntermediateNf true, .known "received Consumer-Info" nefInfo] }
  broken := { sent := subscribing aUdm [] [.holds .isIntermediateNf true, .known "received Consumer-Info" nefInfo] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerInfoIsPassedOn.watch : Watch consumerInfoIsPassedOn where read := about "3gpp-sbi-consumer-info"

/-- An intermediate NF that expects notifications for itself from the target NF may add 3gpp-Sbi-Consumer-Info about itself. -/
abbrev intermediateMayAddItsOwnInfo : Rule (About "3gpp-sbi-consumer-info") where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := subscribes x = true ∧ x.is .isIntermediateNf = true ∧ x.is .expectsNotificationsFromTarget = true
  demands x := ownInfos x ≠ []
  respected := { sent := subscribing aUdm [nefInfo, "service=namf-evts; apiversion=(2); intermediate-nf=true"] [.holds .isIntermediateNf true, .holds .expectsNotificationsFromTarget true, .known "received Consumer-Info" nefInfo] }
  broken := { sent := subscribing aUdm [] [.holds .isIntermediateNf true, .holds .expectsNotificationsFromTarget true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediateMayAddItsOwnInfo.watch : Watch intermediateMayAddItsOwnInfo where read := about "3gpp-sbi-consumer-info"

/-- What an intermediate NF adds about itself in 3gpp-Sbi-Consumer-Info has the parameter that says that it is an intermediate NF. -/
abbrev intermediateMarksItsOwnInfo : Rule (About "3gpp-sbi-consumer-info") where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := subscribes x = true ∧ x.is .isIntermediateNf = true ∧ ownInfos x ≠ []
  demands x := ∀ e ∈ ownInfos x, valuesOf e "intermediate-nf" = ["true"]
  respected := { sent := subscribing aUdm ["service=namf-evts; apiversion=(2); intermediate-nf=true"] [.holds .isIntermediateNf true] }
  broken := { sent := subscribing aUdm ["service=namf-evts; apiversion=(2)"] [.holds .isIntermediateNf true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediateMarksItsOwnInfo.watch : Watch intermediateMarksItsOwnInfo where read := about "3gpp-sbi-consumer-info"

/-- An intermediate NF that has the target NF report directly to the consumer uses at the target NF the highest API version that the consumer, if it indicated its versions, and itself support. -/
abbrev highestCommonVersionIsInvoked : Rule (About "3gpp-sbi-consumer-info") where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := subscribes x = true ∧ x.is .isIntermediateNf = true ∧ x.is .notifiesConsumerDirectly = true ∧ commonVersions x ≠ []
  demands x := versionInPath x.sent.request.path = (commonVersions x).max?
  respected := { sent := subscribing aUdm [] [.holds .isIntermediateNf true, .holds .notifiesConsumerDirectly true, .known "API version of the consumer" "1", .known "API version of the consumer" "2", .known "API version of the intermediate NF" "2", .known "API version of the intermediate NF" "1", .known "API version of the intermediate NF" "3"] }
  broken := { sent := subscribing aUdm [] [.holds .isIntermediateNf true, .holds .notifiesConsumerDirectly true, .known "API version of the consumer" "1", .known "API version of the consumer" "2", .known "API version of the intermediate NF" "2", .known "API version of the intermediate NF" "1"] "v1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def highestCommonVersionIsInvoked.watch : Watch highestCommonVersionIsInvoked where read := about "3gpp-sbi-consumer-info"

/-! ## Decisions -/

/-- Subscribe-Notify uses two TCP connections, one per direction: the consumer is the HTTP client when it subscribes, the producer when it delivers notifications. -/
abbrev eachDirectionHasItsClient : Rule (Decided .hasOwnConnectionAsClient) where
  sources := [⟨"29.500", "6.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .subscribesToNotifications = true ∨ x.is .deliversNotifications = true
  demands x := x.done = true
  respected := { circumstances := [(.subscribesToNotifications, true)], done := true }
  broken := { circumstances := [(.subscribesToNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachDirectionHasItsClient.watch : Watch eachDirectionHasItsClient where read := decided .hasOwnConnectionAsClient

/-- The producer is the HTTP server when the consumer subscribes, the consumer when the producer delivers notifications. -/
abbrev eachDirectionHasItsServer : Rule (Decided .actsAsHttpServer) where
  sources := [⟨"29.500", "6.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .receivesSubscription = true ∨ x.is .receivesNotifications = true
  demands x := x.done = true
  respected := { circumstances := [(.receivesNotifications, true)], done := true }
  broken := { circumstances := [(.receivesNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachDirectionHasItsServer.watch : Watch eachDirectionHasItsServer where read := decided .actsAsHttpServer

/-- A consumer that subscribes gives a callback URI, that is a notification endpoint and a notification correlation ID. -/
abbrev callbackUriIsGiven : Rule (Decided .givesCallbackUri) where
  sources := [⟨"29.500", "6.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .subscribesToNotifications = true
  demands x := x.done = true
  respected := { circumstances := [(.subscribesToNotifications, true)], done := true }
  broken := { circumstances := [(.subscribesToNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackUriIsGiven.watch : Watch callbackUriIsGiven where read := decided .givesCallbackUri

/-- A standalone notification is specified as 29.501 5.3.7 says. -/
abbrev standaloneNotificationIsSpecified : Rule (Decided .specifiesItAsStandalone) where
  sources := [⟨"29.500", "6.2.1"⟩]
  strength := .must
  actors := ["3GPP specification"]
  applies x := x.is .standaloneNotification = true
  demands x := x.done = true
  respected := { circumstances := [(.standaloneNotification, true)], done := true }
  broken := { circumstances := [(.standaloneNotification, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def standaloneNotificationIsSpecified.watch : Watch standaloneNotificationIsSpecified where read := decided .specifiesItAsStandalone

/-- For a notification by direct communication, the producer resolves with DNS the FQDN in the authority of the callback URI. -/
abbrev callbackNameIsResolved : Rule (Decided .resolvesWithDns) where
  sources := [⟨"29.500", "6.2.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .deliversNotifications = true ∧ x.is .directCommunication = true ∧ x.is .callbackAuthorityIsFqdn = true
  demands x := x.done = true
  respected := { circumstances := [(.deliversNotifications, true), (.directCommunication, true), (.callbackAuthorityIsFqdn, true)], done := true }
  broken := { circumstances := [(.deliversNotifications, true), (.directCommunication, true), (.callbackAuthorityIsFqdn, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackNameIsResolved.watch : Watch callbackNameIsResolved where read := decided .resolvesWithDns

/-- If the policy of the operator allows it, a consumer may give to the intermediate NF a default callback URI for use between PLMNs or inside one. -/
abbrev defaultCallbackMayBeGiven : Rule (Decided .givesDefaultCallbackUri) where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .viaIntermediateNf = true ∧ x.is .operatorPolicyAllows = true
  demands x := x.done = true
  respected := { circumstances := [(.viaIntermediateNf, true), (.operatorPolicyAllows, true)], done := true }
  broken := { circumstances := [(.viaIntermediateNf, true), (.operatorPolicyAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultCallbackMayBeGiven.watch : Watch defaultCallbackMayBeGiven where read := decided .givesDefaultCallbackUri

/-- A target NF that received 3gpp-Sbi-Consumer-Info when the subscription was created writes the notifications that it sends directly to the consumer with the features and accepted encodings of the consumer. -/
abbrev notificationFitsTheConsumer : Rule (Decided .bodyFollowsConsumerInfo) where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .consumerInfoReceived = true ∧ x.is .notifiesConsumerDirectly = true
  demands x := x.done = true
  respected := { circumstances := [(.consumerInfoReceived, true), (.notifiesConsumerDirectly, true)], done := true }
  broken := { circumstances := [(.consumerInfoReceived, true), (.notifiesConsumerDirectly, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationFitsTheConsumer.watch : Watch notificationFitsTheConsumer where read := decided .bodyFollowsConsumerInfo

/-- An intermediate NF that received callback roots checks whether the target NF is in the VPLMN or the HPLMN, a target AMF that received them determines the PLMN of the consumer, and each adapts the root of the callback URI. -/
abbrev callbackRootIsAdapted : Rule (Decided .adaptsCallbackRootToThePlmn) where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .callbackRootsReceived = true ∧ (x.is .isIntermediateNf = true ∨ x.is .isTargetAmf = true)
  demands x := x.done = true
  respected := { circumstances := [(.callbackRootsReceived, true), (.isIntermediateNf, true)], done := true }
  broken := { circumstances := [(.callbackRootsReceived, true), (.isIntermediateNf, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackRootIsAdapted.watch : Watch callbackRootIsAdapted where read := decided .adaptsCallbackRootToThePlmn

/-- If the callback URI is the one for use between PLMNs and the target NF is in the HPLMN, the intermediate NF replaces the root of the callback URI by intraPlmnCallbackRoot. -/
abbrev callbackRootIsReplacedAtHome : Rule (Decided .changesCallbackRoot) where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .callbackRootsReceived = true ∧ x.is .isIntermediateNf = true ∧ x.is .callbackIsInterPlmn = true ∧ x.is .targetInHplmn = true
  demands x := x.done = true
  respected := { circumstances := [(.callbackRootsReceived, true), (.isIntermediateNf, true), (.callbackIsInterPlmn, true), (.targetInHplmn, true)], done := true }
  broken := { circumstances := [(.callbackRootsReceived, true), (.isIntermediateNf, true), (.callbackIsInterPlmn, true), (.targetInHplmn, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackRootIsReplacedAtHome.watch : Watch callbackRootIsReplacedAtHome where read := decided .changesCallbackRoot

/-- If the callback URI is the one for use between PLMNs and the target NF is in the VPLMN, the intermediate NF does not change the callback URI. -/
abbrev callbackUriIsKeptForVisited : Rule (Decided .changesCallbackRoot) where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .callbackRootsReceived = true ∧ x.is .isIntermediateNf = true ∧ x.is .callbackIsInterPlmn = true ∧ x.isNot .targetInHplmn = true
  demands x := x.done = false
  respected := { circumstances := [(.callbackRootsReceived, true), (.isIntermediateNf, true), (.callbackIsInterPlmn, true), (.targetInHplmn, false)], done := false }
  broken := { circumstances := [(.callbackRootsReceived, true), (.isIntermediateNf, true), (.callbackIsInterPlmn, true), (.targetInHplmn, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackUriIsKeptForVisited.watch : Watch callbackUriIsKeptForVisited where read := decided .changesCallbackRoot

/-- During inter-AMF mobility, the source AMF forwards to the target AMF the information of the 3gpp-Sbi-Consumer-Info headers that it received. -/
abbrev consumerInfoFollowsTheUe : Rule (Decided .forwardsConsumerInfoToTargetAmf) where
  sources := [⟨"29.500", "6.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.nfType = "AMF" ∧ x.is .consumerInfoReceived = true ∧ x.is .interAmfMobility = true
  demands x := x.done = true
  respected := { nfType := "AMF", circumstances := [(.consumerInfoReceived, true), (.interAmfMobility, true)], done := true }
  broken := { nfType := "AMF", circumstances := [(.consumerInfoReceived, true), (.interAmfMobility, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerInfoFollowsTheUe.watch : Watch consumerInfoFollowsTheUe where read := decided .forwardsConsumerInfoToTargetAmf

/-- Unless the API says otherwise, a producer that receives for a notification 400 with RESOURCE_CONTEXT_NOT_FOUND, or 404 with SUBSCRIPTION_NOT_FOUND, considers the subscription as no longer valid and terminates it. -/
abbrev lostSubscriptionIsTerminated : Rule (Decided .terminatesSubscription) where
  sources := [⟨"29.500", "6.2.3"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := (x.status = 400 ∧ x.cause = some "RESOURCE_CONTEXT_NOT_FOUND" ∨ x.status = 404 ∧ x.cause = some "SUBSCRIPTION_NOT_FOUND") ∧ ¬ x.is .apiSaysOtherwise = true
  demands x := x.done = true
  respected := { status := 404, cause := some "SUBSCRIPTION_NOT_FOUND", circumstances := [], done := true }
  broken := { status := 404, cause := some "SUBSCRIPTION_NOT_FOUND", circumstances := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostSubscriptionIsTerminated.watch : Watch lostSubscriptionIsTerminated where read := decided .terminatesSubscription

/-- Unless the API says otherwise, a producer that receives one or more 404 without application error, or with another one, may consider the subscription as no longer valid and terminate it. -/
abbrev otherNotFoundMayEndIt : Rule (Decided .terminatesSubscription) where
  sources := [⟨"29.500", "6.2.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.status = 404 ∧ x.cause ≠ some "SUBSCRIPTION_NOT_FOUND" ∧ ¬ x.is .apiSaysOtherwise = true
  demands x := x.done = true
  respected := { status := 404, circumstances := [], done := true }
  broken := { status := 404, circumstances := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherNotFoundMayEndIt.watch : Watch otherNotFoundMayEndIt where read := decided .terminatesSubscription

/-- Unless the API says otherwise, a producer that receives one or more 404 without application error, or with another one, does not keep on sending notification requests to this consumer. -/
abbrev notFoundStopsNotifications : Rule (Decided .keepsSendingNotifications) where
  sources := [⟨"29.500", "6.2.3"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := x.status = 404 ∧ x.cause ≠ some "SUBSCRIPTION_NOT_FOUND" ∧ ¬ x.is .apiSaysOtherwise = true
  demands x := x.done = false
  respected := { status := 404, circumstances := [], done := false }
  broken := { status := 404, circumstances := [], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notFoundStopsNotifications.watch : Watch notFoundStopsNotifications where read := decided .keepsSendingNotifications

end FiveG.Sbi
