import FiveG.Amf.ProceduresEvents

/-! How a network function subscribes to the events of the AMF, changes and ends its subscription, and is notified; and how the AMF and the UDM keep their subscriptions alike (29.518 5.3.2). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## The requests -/

/-- What each operation is for. -/
def eventSubscriptionsHaveTheirOperationsCases : List CommonDuty := [
  ⟨"creates a subscription with Subscribe", [["it needs to monitor an event of the AMF", "it has no subscription for the event"]]⟩,
  ⟨"modifies the subscription with Subscribe", [["it has a subscription to events of the AMF", "the events or their options are to change"], ["it has a subscription to events of the AMF for a group of UEs", "members of the group are to be excluded or added"]]⟩,
  ⟨"removes the subscription with Unsubscribe", [["it has a subscription to events of the AMF", "it needs the events no more"]]⟩]
/-- A network function that needs to follow an event of the AMF creates a subscription with Subscribe; it changes one that it created with the same operation, and ends it with Unsubscribe. To take members out of the subscription to a group, or add some, it changes the subscription. -/
abbrev eventSubscriptionsHaveTheirOperations : Rule (AmfDeed "event subscriptions have their operations") where
  sources := [⟨"29.518", "5.3.2.2.1"⟩, ⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩, ⟨"29.518", "5.3.2.2.4"⟩, ⟨"29.518", "5.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue eventSubscriptionsHaveTheirOperationsCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "creates a subscription with Subscribe", told := [("it needs to monitor an event of the AMF", true), ("it has no subscription for the event", true)], done := true }
  broken := { nfType := "SMF", deed := "removes the subscription with Unsubscribe", told := [("it has a subscription to events of the AMF", true), ("it needs the events no more", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventSubscriptionsHaveTheirOperations.watch : Watch eventSubscriptionsHaveTheirOperations where read := amfDeeds "event subscriptions have their operations"

/-- For whom it may subscribe. -/
def eventsMayBeFollowedForAnotherCases : List CommonDuty := [
  ⟨"subscribes to events of the AMF with Subscribe", [["it wants to be notified of events of the AMF"], ["another network function wants to be notified of events of the AMF"]]⟩]
/-- A network function may subscribe to events for itself, or for another one. -/
abbrev eventsMayBeFollowedForAnother : Rule (AmfDeed "events may be followed for another") where
  sources := [⟨"29.518", "5.3.1.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue eventsMayBeFollowedForAnotherCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "subscribes to events of the AMF with Subscribe", told := [("it wants to be notified of events of the AMF", true)], done := true }
  broken := { nfType := "SMF", deed := "subscribes to events of the AMF with Subscribe", told := [("it wants to be notified of events of the AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsMayBeFollowedForAnother.watch : Watch eventsMayBeFollowedForAnother where read := amfDeeds "events may be followed for another"

/-- The operations of this rule. -/
def eventRequestsHaveTheirMethodAndUriOperations : List String := ["Event Subscribe", "Event Subscribe for an AMF set", "Event Subscribe, to change a subscription", "Event Subscribe for an AMF set, to change a subscription", "Event Unsubscribe", "Event Unsubscribe for an AMF set", "Event Notify"]
/-- A request on a subscription to events has the method and the URI of its operation (`eventProcedures`): a POST on the collection of subscriptions, or on that of the subscriptions of an AMF set; a PATCH or a DELETE on one of them. A notification is a POST on the URI that the consumer gave. -/
abbrev eventRequestsHaveTheirMethodAndUri : Rule (AmfSent "event requests have their method and uri") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩, ⟨"29.518", "5.3.2.2.4"⟩, ⟨"29.518", "5.3.2.3.1"⟩, ⟨"29.518", "5.3.2.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isRequest && x.byNf && x.intent.any eventRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"nfId\":\"n1\",\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":7,\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"supi\":\"imsi-123450000000001\"}}", intent := some "Event Subscribe" }
  broken := { sent := { procedureAsk "Event Notify" with request := { (procedureAsk "Event Notify").request with method := "HEAD" } }, intent := some "Event Notify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventRequestsHaveTheirMethodAndUri.watch : Watch eventRequestsHaveTheirMethodAndUri where read := amfMessages "event requests have their method and uri"

/-- What a new subscription has. -/
def newEventSubscriptionHasItsContentContents : List ProcedureContent := [
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "nfId"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "eventNotifyUri"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "notifyCorrelationId"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "eventList", "*", "type"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "nfId"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "eventNotifyUri"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "notifyCorrelationId"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "eventList", "*", "type"], []⟩]
/-- A new subscription has the instance identity of the network function that creates it, the URI for the notifications, the correlation identity that they will have, and the events, each with its type. -/
abbrev newEventSubscriptionHasItsContent : Rule (AmfSent "new event subscription has its content") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents newEventSubscriptionHasItsContentContents).isEmpty
  demands x := (x.contents newEventSubscriptionHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"nfId\":\"n1\",\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":7,\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"supi\":\"imsi-123450000000001\"}}" }
  broken := { sent := procedureAsk "Event Subscribe for an AMF set" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newEventSubscriptionHasItsContent.watch : Watch newEventSubscriptionHasItsContent where read := amfMessages "new event subscription has its content"

/-- A new subscription has one target: a UE, by its SUPI, its PEI or its GPSI; a group, by its identity; or any UE, by the flag `anyUE`. -/
abbrev newEventSubscriptionHasOneTarget : Rule (AmfSent "new event subscription has one target") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.newSubscription.isSome
  demands x := x.newSubscription.any fun s => (targetsOf s).length == 1
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"nfId\":\"n1\",\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"groupId\":\"a\"}}" }
  broken := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"nfId\":\"n1\",\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"7\",\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}]}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newEventSubscriptionHasOneTarget.watch : Watch newEventSubscriptionHasOneTarget where read := amfMessages "new event subscription has one target"

/-- What it may have. -/
def newEventSubscriptionMayHaveOptionsContents : List ProcedureContent := [
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "eventList", "*", "immediateFlag"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "eventList", "*", "locationFilterList"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "eventList", "*", "areaList"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "eventList", "*", "refId"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "eventList", "*", "uePosCapRequestedInd"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "options", "trigger"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "options", "maxReports"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "options", "expiry"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "options", "sampRatio"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "options", "partitioningCriteria"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "options", "repPeriod"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["subscription", "options", "varRepPeriodInfo"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "eventList", "*", "immediateFlag"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "eventList", "*", "locationFilterList"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "eventList", "*", "areaList"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "eventList", "*", "refId"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "eventList", "*", "uePosCapRequestedInd"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "options", "trigger"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "options", "maxReports"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "options", "expiry"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "options", "sampRatio"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "options", "partitioningCriteria"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "options", "repPeriod"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["subscription", "options", "varRepPeriodInfo"], []⟩,
  ⟨"Event Subscribe", 0, [["the EneNA feature is supported"]], [], [], ["subscription", "options", "notifFlag"], []⟩,
  ⟨"Event Subscribe", 0, [["the ENAPH3 feature is supported"]], [], [], ["subscription", "options", "mutingExcInstructions"], []⟩,
  ⟨"Event Subscribe", 0, [[]], [], [], ["udrRestartInd"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [["the EneNA feature is supported"]], [], [], ["subscription", "options", "notifFlag"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [["the ENAPH3 feature is supported"]], [], [], ["subscription", "options", "mutingExcInstructions"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [[]], [], [], ["udrRestartInd"], []⟩]
/-- A new subscription may also say, for an event, that its state is wanted at once, with which filters it is reported, its reference identity and that the positioning capabilities of the UE are wanted; and for the whole, how events are reported, how many reports there are at most, when it ends, which share of the UEs it is for and by which criteria these are divided first, and the period of reports, fixed or by conditions. It may also have the flag that turns notifications on and off, the instructions for exceptions while they are muted, and the indication that data of the UDR were restored. -/
abbrev newEventSubscriptionMayHaveOptions : Rule (AmfSent "new event subscription may have options") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents newEventSubscriptionMayHaveOptionsContents).isEmpty
  demands x := (x.contents newEventSubscriptionMayHaveOptionsContents).any x.contains
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"nfId\":\"n1\",\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":7,\"eventList\":[{\"type\":\"TIMEZONE_REPORT\",\"immediateFlag\":{\"x\":1},\"locationFilterList\":{\"x\":1},\"areaList\":{\"x\":1},\"refId\":{\"x\":1},\"uePosCapRequestedInd\":{\"x\":1}}],\"supi\":\"imsi-123450000000001\",\"options\":{\"trigger\":{\"x\":1},\"maxReports\":{\"x\":1},\"expiry\":{\"x\":1},\"sampRatio\":{\"x\":1},\"partitioningCriteria\":{\"x\":1},\"repPeriod\":{\"x\":1},\"varRepPeriodInfo\":{\"x\":1}}},\"udrRestartInd\":{\"x\":1}}" }
  broken := { sent := procedureAsk "Event Subscribe" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newEventSubscriptionMayHaveOptions.watch : Watch newEventSubscriptionMayHaveOptions where read := amfMessages "new event subscription may have options"

/-- What it then lacks. -/
def mutingNeedsItsFeatureContents : List ProcedureContent := [
  ⟨"Event Subscribe", 0, [["the EneNA feature is not supported"]], [], [], ["subscription", "options", "notifFlag"], []⟩,
  ⟨"Event Subscribe", 0, [["the ENAPH3 feature is not supported"]], [], [], ["subscription", "options", "mutingExcInstructions"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [["the EneNA feature is not supported"]], [], [], ["subscription", "options", "notifFlag"], []⟩,
  ⟨"Event Subscribe for an AMF set", 0, [["the ENAPH3 feature is not supported"]], [], [], ["subscription", "options", "mutingExcInstructions"], []⟩]
/-- A new subscription has no flag for the notifications when the feature EneNA is not supported, and no instructions for exceptions while they are muted when ENAPH3 is not. -/
abbrev mutingNeedsItsFeature : Rule (AmfSent "muting needs its feature") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents mutingNeedsItsFeatureContents).isEmpty
  demands x := (x.contents mutingNeedsItsFeatureContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "Event Subscribe" "{\"subscription\":{\"nfId\":\"n1\",\"eventNotifyUri\":\"http://smf1.example.com/notify/7\",\"notifyCorrelationId\":7,\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"supi\":\"imsi-123450000000001\"}}", told := [("the EneNA feature is not supported", true)] }
  broken := { sent := procedureAsk "Event Subscribe for an AMF set" "{\"subscription\":{\"options\":{\"mutingExcInstructions\":{\"x\":1}}}}", told := [("the ENAPH3 feature is not supported", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mutingNeedsItsFeature.watch : Watch mutingNeedsItsFeature where read := amfMessages "muting needs its feature"

/-- The request to take members out of the subscription to a group, or to add some, names them, in one of the lists of excluded or included members. -/
abbrev groupMembersAreNamedInTheRequest : Rule (AmfSent "group members are named in the request") where
  sources := [⟨"29.518", "5.3.2.2.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is "the request excludes or adds members of the group" && x.invokes ["Event Subscribe, to change a subscription", "Event Subscribe for an AMF set, to change a subscription"]
  demands x := (placesIn ["*", "path"] x.json).any fun p => ["excludeSupiList", "excludeGpsiList", "includeSupiList", "includeGpsiList"].any (mentions (plainText p))
  respected := { sent := procedureAsk "Event Subscribe, to change a subscription" "[{\"op\":\"add\",\"path\":\"/excludeSupiList\",\"value\":[\"imsi-123450000000001\"]}]", told := [("the request excludes or adds members of the group", true)] }
  broken := { sent := procedureAsk "Event Subscribe, to change a subscription" "[{\"op\":\"replace\",\"path\":\"/options/expiry\",\"value\":\"2026-01-02T00:00:00Z\"}]", told := [("the request excludes or adds members of the group", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupMembersAreNamedInTheRequest.watch : Watch groupMembersAreNamedInTheRequest where read := amfMessages "group members are named in the request"

/-- When this is possible. -/
def notificationsMayBeTurnedOnAndOffCases : List CommonDuty := [
  ⟨"modifies notifFlag with a PATCH request", [["it has a subscription to events of the AMF", "it and the AMF support the EneNA feature"]]⟩]
/-- When it and the AMF both support EneNA, a consumer may change with a PATCH the flag `notifFlag` of its subscription. -/
abbrev notificationsMayBeTurnedOnAndOff : Rule (AmfDeed "notifications may be turned on and off") where
  sources := [⟨"29.518", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue notificationsMayBeTurnedOnAndOffCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "modifies notifFlag with a PATCH request", told := [("it has a subscription to events of the AMF", true), ("it and the AMF support the EneNA feature", true)], done := true }
  broken := { nfType := "SMF", deed := "modifies notifFlag with a PATCH request", told := [("it has a subscription to events of the AMF", true), ("it and the AMF support the EneNA feature", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationsMayBeTurnedOnAndOff.watch : Watch notificationsMayBeTurnedOnAndOff where read := amfDeeds "notifications may be turned on and off"

/-- When it is not. -/
def flagNeedsItsFeatureCases : List CommonDuty := [
  ⟨"modifies notifFlag with a PATCH request", [["it or the AMF does not support the EneNA feature"]]⟩]
/-- A consumer does not change `notifFlag` when it or the AMF does not support EneNA. -/
abbrev flagNeedsItsFeature : Rule (AmfDeed "flag needs its feature") where
  sources := [⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue flagNeedsItsFeatureCases
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "modifies notifFlag with a PATCH request", told := [("it or the AMF does not support the EneNA feature", true)], done := false }
  broken := { nfType := "SMF", deed := "modifies notifFlag with a PATCH request", told := [("it or the AMF does not support the EneNA feature", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagNeedsItsFeature.watch : Watch flagNeedsItsFeature where read := amfDeeds "flag needs its feature"

/-- What the consumer does. -/
def expiredSubscriptionIsMadeAnewCases : List CommonDuty := [
  ⟨"creates a new subscription", [["its subscription has expired", "it wants to keep receiving notifications"]]⟩,
  ⟨"considers the subscription to be valid without an expiry time", [["the answer to its subscription has no expiry time"]]⟩]
/-- After its subscription has expired, a consumer that still wants the notifications creates a new one. Without an expiry time in the answer, it takes the subscription as valid without an end. -/
abbrev expiredSubscriptionIsMadeAnew : Rule (AmfDeed "expired subscription is made anew") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue expiredSubscriptionIsMadeAnewCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "creates a new subscription", told := [("its subscription has expired", true), ("it wants to keep receiving notifications", true)], done := true }
  broken := { nfType := "SMF", deed := "considers the subscription to be valid without an expiry time", told := [("the answer to its subscription has no expiry time", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiredSubscriptionIsMadeAnew.watch : Watch expiredSubscriptionIsMadeAnew where read := amfDeeds "expired subscription is made anew"

/-! ## The answers -/

/-- The codes of success. -/
def eventSuccessHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"Event Subscribe", [[]], [], [201]⟩,
  ⟨"Event Subscribe for an AMF set", [[]], [], [201]⟩,
  ⟨"Event Subscribe, to change a subscription", [[]], [], [200]⟩,
  ⟨"Event Subscribe for an AMF set, to change a subscription", [[]], [], [200]⟩,
  ⟨"Event Unsubscribe", [[]], [], [204]⟩,
  ⟨"Event Unsubscribe for an AMF set", [[]], [], [204]⟩]
/-- A request on a subscription to events that succeeds is answered with the code of its operation: 201 when one is created, 200 when it is changed, 204 when it is ended. -/
abbrev eventSuccessHasItsCode : Rule (AmfSent "event success has its code") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩, ⟨"29.518", "5.3.2.2.4"⟩, ⟨"29.518", "5.3.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers eventSuccessHasItsCodeCodes).isEmpty
  demands x := (x.answers eventSuccessHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "Event Subscribe" 201 "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}]}}" (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "Event Unsubscribe for an AMF set" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventSuccessHasItsCode.watch : Watch eventSuccessHasItsCode where read := amfMessages "event success has its code"

/-- What each answer has. -/
def eventAnswersHaveTheirContentContents : List ProcedureContent := [
  ⟨"Event Subscribe", 201, [[]], [], [], ["(header)", "location"], []⟩,
  ⟨"Event Subscribe", 201, [[]], [], [], ["subscription", "eventList", "*", "type"], []⟩,
  ⟨"Event Subscribe for an AMF set", 201, [[]], [], [], ["(header)", "location"], []⟩,
  ⟨"Event Subscribe for an AMF set", 201, [[]], [], [], ["subscription", "eventList", "*", "type"], []⟩,
  ⟨"Event Subscribe, to change a subscription", 200, [[]], [], [], ["subscription"], []⟩,
  ⟨"Event Subscribe for an AMF set, to change a subscription", 200, [[]], [], [], ["subscription"], []⟩]
/-- The answer 201 has the URI of the new subscription in its Location header, and the events that could be subscribed to. The answer 200 has the subscription as it is after the change. -/
abbrev eventAnswersHaveTheirContent : Rule (AmfSent "event answers have their content") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩, ⟨"29.518", "5.3.2.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents eventAnswersHaveTheirContentContents).isEmpty
  demands x := (x.contents eventAnswersHaveTheirContentContents).all x.contains
  respected := { sent := procedureAnswer "Event Subscribe" 201 "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}]}}" (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "Event Subscribe for an AMF set, to change a subscription" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventAnswersHaveTheirContent.watch : Watch eventAnswersHaveTheirContent where read := amfMessages "event answers have their content"

/-- What is no reason to refuse. -/
def subscriptionsAreAcceptedInTheseCasesCases : List CommonDuty := [
  ⟨"accepts the request", [["it received a request to create a subscription with several events", "some of the events, but not all, cannot be subscribed", "no other reason exists to reject the request"], ["it received a request to create a subscription", "the subscription is for a group of UEs", "it does not currently serve a UE of the target", "no other reason exists to reject the request"], ["it received a request to create a subscription", "the subscription is for any UE", "it does not currently serve a UE of the target", "no other reason exists to reject the request"], ["it received a request to modify a subscription", "the subscription is for a group of UEs", "it does not currently serve a UE of the target", "no other reason exists to reject the request"], ["it received a request to modify a subscription", "the subscription is for any UE", "it does not currently serve a UE of the target", "no other reason exists to reject the request"]]⟩]
/-- The AMF accepts a new subscription when only some of its events cannot be subscribed to. It also accepts one for a group or for any UE, and a change of one, when it serves no such UE at present, unless there is another reason to refuse. -/
abbrev subscriptionsAreAcceptedInTheseCases : Rule (AmfDeed "subscriptions are accepted in these cases") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue subscriptionsAreAcceptedInTheseCasesCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "accepts the request", told := [("it received a request to create a subscription with several events", true), ("some of the events, but not all, cannot be subscribed", true), ("no other reason exists to reject the request", true)], done := true }
  broken := { nfType := "AMF", deed := "accepts the request", told := [("it received a request to create a subscription with several events", true), ("some of the events, but not all, cannot be subscribed", true), ("no other reason exists to reject the request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionsAreAcceptedInTheseCases.watch : Watch subscriptionsAreAcceptedInTheseCases where read := amfDeeds "subscriptions are accepted in these cases"

/-- When the state is there. -/
def presentStateIsInTheAnswerContents : List ProcedureContent := [
  ⟨"Event Subscribe", 201, [["the current status of the events is available", "the consumer subscribes for itself"], ["the current status of the events is available", "the consumer subscribes on behalf of another NF, with the support of IERSR indicated"]], [], [(["subscription", "eventList", "*", "immediateFlag"], "true")], ["reportList"], []⟩,
  ⟨"Event Subscribe for an AMF set", 201, [["the current status of the events is available", "the consumer subscribes for itself"]], [], [(["subscription", "eventList", "*", "immediateFlag"], "true")], ["reportList"], []⟩,
  ⟨"Event Subscribe, to change a subscription", 200, [["the request adds events with the immediate flag set", "the current status of the events is available", "the consumer subscribes for itself"]], [], [], ["reportList"], []⟩,
  ⟨"Event Subscribe for an AMF set, to change a subscription", 200, [["the request adds events with the immediate flag set", "the current status of the events is available", "the consumer subscribes for itself"]], [], [], ["reportList"], []⟩]
/-- The answer has the present state of the events whose immediate flag is set, where it is available: for a new subscription, when the consumer subscribes for itself, or for another network function with the feature IERSR; for events added to one, when the consumer subscribed for itself. -/
abbrev presentStateIsInTheAnswer : Rule (AmfSent "present state is in the answer") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents presentStateIsInTheAnswerContents).isEmpty
  demands x := (x.contents presentStateIsInTheAnswerContents).all x.contains
  respected := { sent := procedureAnswer "Event Subscribe" 201 "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}]},\"reportList\":{\"x\":1}}" (headers := [("location", "http://amf1.example.com/x/7")]) (asked := "{\"subscription\":{\"eventList\":[{\"immediateFlag\":true}]}}"), told := [("the current status of the events is available", true), ("the consumer subscribes for itself", true)] }
  broken := { sent := procedureAnswer "Event Subscribe for an AMF set, to change a subscription" 200, told := [("the request adds events with the immediate flag set", true), ("the current status of the events is available", true), ("the consumer subscribes for itself", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presentStateIsInTheAnswer.watch : Watch presentStateIsInTheAnswer where read := amfMessages "present state is in the answer"

/-- When the state is not there. -/
def presentStateIsNotForTheIntermediaryContents : List ProcedureContent := [
  ⟨"Event Subscribe", 201, [["the consumer has not indicated the support of IERSR"]], [], [(["subscription", "eventList", "*", "immediateFlag"], "true"), (["subscription", "subsChangeNotifyUri"], "")], ["reportList"], []⟩,
  ⟨"Event Subscribe for an AMF set", 201, [["the consumer has not indicated the support of IERSR"]], [], [(["subscription", "eventList", "*", "immediateFlag"], "true"), (["subscription", "subsChangeNotifyUri"], "")], ["reportList"], []⟩,
  ⟨"Event Subscribe, to change a subscription", 200, [["the request adds events with the immediate flag set", "the consumer had subscribed on behalf of another NF"]], [], [], ["reportList"], []⟩,
  ⟨"Event Subscribe for an AMF set, to change a subscription", 200, [["the request adds events with the immediate flag set", "the consumer had subscribed on behalf of another NF"]], [], [], ["reportList"], []⟩]
/-- The answer does not have this state when the consumer subscribes for another network function: for a new subscription, without the feature IERSR; for events added to one. -/
abbrev presentStateIsNotForTheIntermediary : Rule (AmfSent "present state is not for the intermediary") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents presentStateIsNotForTheIntermediaryContents).isEmpty
  demands x := (x.contents presentStateIsNotForTheIntermediaryContents).all fun r => !x.contains r
  respected := { sent := procedureAnswer "Event Subscribe" 201 "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}]}}" (headers := [("location", "http://amf1.example.com/x/7")]) (asked := "{\"subscription\":{\"eventList\":[{\"immediateFlag\":true}],\"subsChangeNotifyUri\":{\"x\":1}}}"), told := [("the consumer has not indicated the support of IERSR", true)] }
  broken := { sent := procedureAnswer "Event Subscribe for an AMF set, to change a subscription" 200 "{\"reportList\":{\"x\":1}}", told := [("the request adds events with the immediate flag set", true), ("the consumer had subscribed on behalf of another NF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presentStateIsNotForTheIntermediary.watch : Watch presentStateIsNotForTheIntermediary where read := amfMessages "present state is not for the intermediary"

/-- When it is sent. -/
def presentStateGoesToTheThirdPartyCases : List CommonDuty := [
  ⟨"sends a notification with the current status of the events directly to the third NF", [["it created a subscription on behalf of a third NF, with the immediate flag set for events", "the consumer has not indicated the support of IERSR"], ["it added events with the immediate flag set to a subscription on behalf of a third NF", "the current status of the events is available"]]⟩]
/-- In these cases the AMF sends the present state in a notification directly to the third network function. -/
abbrev presentStateGoesToTheThirdParty : Rule (AmfDeed "present state goes to the third party") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue presentStateGoesToTheThirdPartyCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends a notification with the current status of the events directly to the third NF", told := [("it created a subscription on behalf of a third NF, with the immediate flag set for events", true), ("the consumer has not indicated the support of IERSR", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a notification with the current status of the events directly to the third NF", told := [("it created a subscription on behalf of a third NF, with the immediate flag set for events", true), ("the consumer has not indicated the support of IERSR", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presentStateGoesToTheThirdParty.watch : Watch presentStateGoesToTheThirdParty where read := amfDeeds "present state goes to the third party"

/-- Where it stands. -/
def answerMayHaveAnExpiryContents : List ProcedureContent := [
  ⟨"Event Subscribe", 201, [[]], [], [], ["subscription", "options", "expiry"], []⟩,
  ⟨"Event Subscribe for an AMF set", 201, [[]], [], [], ["subscription", "options", "expiry"], []⟩]
/-- By the policy of the operator, and looking at the time in the request, the AMF may give the time when the new subscription ends. -/
abbrev answerMayHaveAnExpiry : Rule (AmfSent "answer may have an expiry") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents answerMayHaveAnExpiryContents).isEmpty
  demands x := (x.contents answerMayHaveAnExpiryContents).any x.contains
  respected := { sent := procedureAnswer "Event Subscribe" 201 "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"options\":{\"expiry\":{\"x\":1}}}}" (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "Event Subscribe" 201 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerMayHaveAnExpiry.watch : Watch answerMayHaveAnExpiry where read := amfMessages "answer may have an expiry"

/-- The answer to a request that changes the time when the subscription ends has such a time. -/
abbrev changedExpiryIsAnswered : Rule (AmfSent "changed expiry is answered") where
  sources := [⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && ((placesIn ["*", "path"] x.askedJson).any fun p => mentions (plainText p) "expiry") && x.procedureIn ["Event Subscribe, to change a subscription", "Event Subscribe for an AMF set, to change a subscription"]
  demands x := x.shows (["subscription", "options", "expiry"], "")
  respected := { sent := procedureAnswer "Event Subscribe, to change a subscription" 200 "{\"subscription\":{\"options\":{\"trigger\":\"CONTINUOUS\",\"expiry\":\"2026-01-02T00:00:00Z\"}}}" (asked := "[{\"op\":\"replace\",\"path\":\"/options/expiry\",\"value\":\"2026-01-03T00:00:00Z\"}]") }
  broken := { sent := procedureAnswer "Event Subscribe, to change a subscription" 200 "{\"subscription\":{}}" (asked := "[{\"op\":\"replace\",\"path\":\"/options/expiry\",\"value\":\"2026-01-03T00:00:00Z\"}]") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedExpiryIsAnswered.watch : Watch changedExpiryIsAnswered where read := amfMessages "changed expiry is answered"

/-- What the AMF avoids. -/
def eventExpiryTimesAreSpreadCases : List CommonDuty := [
  ⟨"gives this expiry time to the subscription", [["many subscriptions already have this expiry time"]]⟩]
/-- The AMF does not give the same expiry time to many subscriptions, which would all end and be created again at once. -/
abbrev eventExpiryTimesAreSpread : Rule (AmfDeed "event expiry times are spread") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue eventExpiryTimesAreSpreadCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "gives this expiry time to the subscription", told := [("many subscriptions already have this expiry time", true)], done := false }
  broken := { nfType := "AMF", deed := "gives this expiry time to the subscription", told := [("many subscriptions already have this expiry time", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventExpiryTimesAreSpread.watch : Watch eventExpiryTimesAreSpread where read := amfDeeds "event expiry times are spread"

/-- Where this stands. -/
def mutingSettingsMayBeToldContents : List ProcedureContent := [
  ⟨"Event Subscribe", 201, [["the request sets notifFlag to DEACTIVATE and has muting exception instructions, and both sides support EneNA and ENAPH3"]], [], [], ["subscription", "options", "mutingNotSettings"], []⟩,
  ⟨"Event Subscribe for an AMF set", 201, [["the request sets notifFlag to DEACTIVATE and has muting exception instructions, and both sides support EneNA and ENAPH3"]], [], [], ["subscription", "options", "mutingNotSettings"], []⟩,
  ⟨"Event Subscribe, to change a subscription", 200, [["the request sets notifFlag to DEACTIVATE and has muting exception instructions, and both sides support EneNA and ENAPH3"]], [], [], ["subscription", "options", "mutingNotSettings"], []⟩,
  ⟨"Event Subscribe for an AMF set, to change a subscription", 200, [["the request sets notifFlag to DEACTIVATE and has muting exception instructions, and both sides support EneNA and ENAPH3"]], [], [], ["subscription", "options", "mutingNotSettings"], []⟩]
/-- When the request turns the notifications off with instructions for exceptions, and both sides have the features, the answer may say how many notifications the AMF can store and for how long. -/
abbrev mutingSettingsMayBeTold : Rule (AmfSent "muting settings may be told") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents mutingSettingsMayBeToldContents).isEmpty
  demands x := (x.contents mutingSettingsMayBeToldContents).any x.contains
  respected := { sent := procedureAnswer "Event Subscribe" 201 "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}],\"options\":{\"mutingNotSettings\":{\"x\":1}}}}" (headers := [("location", "http://amf1.example.com/x/7")]), told := [("the request sets notifFlag to DEACTIVATE and has muting exception instructions, and both sides support EneNA and ENAPH3", true)] }
  broken := { sent := procedureAnswer "Event Subscribe" 201, told := [("the request sets notifFlag to DEACTIVATE and has muting exception instructions, and both sides support EneNA and ENAPH3", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mutingSettingsMayBeTold.watch : Watch mutingSettingsMayBeTold where read := amfMessages "muting settings may be told"

/-- How it is refused. -/
def unservedUeIsRefusedCases : List ProcedureRefusal := [
  ⟨"Event Subscribe", [["the subscription is for one UE", "the UE is not served by the AMF"]], [], 403, "UE_NOT_SERVED_BY_AMF"⟩]
/-- A subscription to one UE that the AMF does not serve is refused with 403 and `UE_NOT_SERVED_BY_AMF`, unless the request is redirected to another AMF that serves the UE. -/
abbrev unservedUeIsRefused : Rule (AmfSent "unserved ue is refused") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.refusals unservedUeIsRefusedCases).isEmpty
  demands x := (x.refusals unservedUeIsRefusedCases).any x.refusesAs
  respected := { sent := procedureAnswer "Event Subscribe" 403 "{\"cause\":\"UE_NOT_SERVED_BY_AMF\"}", told := [("the subscription is for one UE", true), ("the UE is not served by the AMF", true)] }
  broken := { sent := procedureAnswer "Event Subscribe" 400, told := [("the subscription is for one UE", true), ("the UE is not served by the AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unservedUeIsRefused.watch : Watch unservedUeIsRefused where read := amfMessages "unserved ue is refused"

/-- How it may be refused. -/
def mutingInstructionsMayBeRefusedCases : List ProcedureRefusal := [
  ⟨"Event Subscribe", [["the AMF cannot accept the muting exception instructions in the request"]], [], 403, "MUTING_EXC_INSTR_NOT_ACCEPTED"⟩,
  ⟨"Event Subscribe for an AMF set", [["the AMF cannot accept the muting exception instructions in the request"]], [], 403, "MUTING_EXC_INSTR_NOT_ACCEPTED"⟩,
  ⟨"Event Subscribe, to change a subscription", [["the AMF cannot accept the muting exception instructions in the request"]], [], 403, "MUTING_EXC_INSTR_NOT_ACCEPTED"⟩,
  ⟨"Event Subscribe for an AMF set, to change a subscription", [["the AMF cannot accept the muting exception instructions in the request"]], [], 403, "MUTING_EXC_INSTR_NOT_ACCEPTED"⟩]
/-- When the AMF cannot accept the instructions for exceptions while the notifications are muted, it may refuse a new subscription, or its change, with 403 and `MUTING_EXC_INSTR_NOT_ACCEPTED`. -/
abbrev mutingInstructionsMayBeRefused : Rule (AmfSent "muting instructions may be refused") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.refusals mutingInstructionsMayBeRefusedCases).isEmpty
  demands x := (x.refusals mutingInstructionsMayBeRefusedCases).any x.refusesAs
  respected := { sent := procedureAnswer "Event Subscribe" 403 "{\"cause\":\"MUTING_EXC_INSTR_NOT_ACCEPTED\"}", told := [("the AMF cannot accept the muting exception instructions in the request", true)] }
  broken := { sent := procedureAnswer "Event Subscribe for an AMF set, to change a subscription" 400, told := [("the AMF cannot accept the muting exception instructions in the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mutingInstructionsMayBeRefused.watch : Watch mutingInstructionsMayBeRefused where read := amfMessages "muting instructions may be refused"

/-- When it is not told. -/
def mutingSettingsNeedTheirFeatureContents : List ProcedureContent := [
  ⟨"Event Subscribe", 201, [["one of the sides does not support the ENAPH3 feature"], ["the request has no muting exception instructions"]], [], [], ["subscription", "options", "mutingNotSettings"], []⟩,
  ⟨"Event Subscribe for an AMF set", 201, [["one of the sides does not support the ENAPH3 feature"], ["the request has no muting exception instructions"]], [], [], ["subscription", "options", "mutingNotSettings"], []⟩,
  ⟨"Event Subscribe, to change a subscription", 200, [["one of the sides does not support the ENAPH3 feature"], ["the request has no muting exception instructions"]], [], [], ["subscription", "options", "mutingNotSettings"], []⟩,
  ⟨"Event Subscribe for an AMF set, to change a subscription", 200, [["one of the sides does not support the ENAPH3 feature"], ["the request has no muting exception instructions"]], [], [], ["subscription", "options", "mutingNotSettings"], []⟩]
/-- The answer does not say this when one of the sides does not support ENAPH3, or when the request had no instructions for exceptions. -/
abbrev mutingSettingsNeedTheirFeature : Rule (AmfSent "muting settings need their feature") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents mutingSettingsNeedTheirFeatureContents).isEmpty
  demands x := (x.contents mutingSettingsNeedTheirFeatureContents).all fun r => !x.contains r
  respected := { sent := procedureAnswer "Event Subscribe" 201 "{\"subscription\":{\"eventList\":[{\"type\":\"TIMEZONE_REPORT\"}]}}" (headers := [("location", "http://amf1.example.com/x/7")]), told := [("one of the sides does not support the ENAPH3 feature", true)] }
  broken := { sent := procedureAnswer "Event Subscribe for an AMF set, to change a subscription" 200 "{\"subscription\":{\"options\":{\"mutingNotSettings\":{\"x\":1}}}}", told := [("one of the sides does not support the ENAPH3 feature", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mutingSettingsNeedTheirFeature.watch : Watch mutingSettingsNeedTheirFeature where read := amfMessages "muting settings need their feature"

/-- A request is not refused with `UE_NOT_SERVED_BY_AMF` when the AMF serves the UE, nor with `MUTING_EXC_INSTR_NOT_ACCEPTED` when it can accept the instructions or there are none. -/
abbrev refusalOfASubscriptionIsTrue : Rule (AmfSent "refusal of asubscription is true") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && (x.is "the UE of the subscription is served by the AMF" || x.is "the AMF can accept the muting exception instructions in the request, or the request has none") && x.procedureIn ["Event Subscribe", "Event Subscribe for an AMF set", "Event Subscribe, to change a subscription", "Event Subscribe for an AMF set, to change a subscription"]
  demands x := (x.is "the UE of the subscription is served by the AMF" && x.errorGiven == some "UE_NOT_SERVED_BY_AMF" || x.is "the AMF can accept the muting exception instructions in the request, or the request has none" && x.errorGiven == some "MUTING_EXC_INSTR_NOT_ACCEPTED") == false
  respected := { sent := procedureAnswer "Event Subscribe" 501 "{\"cause\":\"UNSUPPORTED_EVENT_TYPE\"}", told := [("the UE of the subscription is served by the AMF", true)] }
  broken := { sent := procedureAnswer "Event Subscribe" 403 "{\"cause\":\"UE_NOT_SERVED_BY_AMF\"}", told := [("the UE of the subscription is served by the AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalOfASubscriptionIsTrue.watch : Watch refusalOfASubscriptionIsTrue where read := amfMessages "refusal of asubscription is true"

/-- The codes and the application errors, from the tables of 6.2.3. -/
def eventFailures : List ProcedureFailure := [
  ⟨"Event Subscribe", [(307, []), (308, []), (403, ["UE_NOT_SERVED_BY_AMF", "MUTING_EXC_INSTR_NOT_ACCEPTED"]), (501, ["UNSUPPORTED_EVENT_TYPE"])], ""⟩,
  ⟨"Event Subscribe for an AMF set", [(307, []), (308, []), (403, ["MUTING_EXC_INSTR_NOT_ACCEPTED"]), (501, ["UNSUPPORTED_EVENT_TYPE"])], ""⟩,
  ⟨"Event Subscribe, to change a subscription", [(307, []), (308, []), (403, ["MUTING_EXC_INSTR_NOT_ACCEPTED"]), (404, ["SUBSCRIPTION_NOT_FOUND"]), (501, ["UNSUPPORTED_EVENT_TYPE"])], ""⟩,
  ⟨"Event Subscribe for an AMF set, to change a subscription", [(307, []), (308, []), (403, ["MUTING_EXC_INSTR_NOT_ACCEPTED"]), (404, ["SUBSCRIPTION_NOT_FOUND"]), (501, ["UNSUPPORTED_EVENT_TYPE"])], ""⟩,
  ⟨"Event Unsubscribe", [(307, []), (308, []), (404, ["SUBSCRIPTION_NOT_FOUND"])], ""⟩,
  ⟨"Event Unsubscribe for an AMF set", [(307, []), (308, []), (404, ["SUBSCRIPTION_NOT_FOUND"])], ""⟩]
/-- A request on a subscription to events that fails or is redirected is answered with a code that the table of its operation lists (`eventFailures`), or with an error code that 29.500 makes mandatory for the method. -/
abbrev failedEventRequestHasAListedCode : Rule (AmfSent "failed event request has alisted code") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩, ⟨"29.518", "5.3.2.2.4"⟩, ⟨"29.518", "5.3.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures eventFailures).isEmpty
  demands x := (x.failures eventFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "Event Subscribe" 501 "{\"cause\":\"UNSUPPORTED_EVENT_TYPE\"}" }
  broken := { sent := procedureAnswer "Event Unsubscribe for an AMF set" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedEventRequestHasAListedCode.watch : Watch failedEventRequestHasAListedCode where read := amfMessages "failed event request has alisted code"

/-- An answer 4xx or 5xx has problem details. With a code for which the table has application errors, their cause is one of these, or one that 29.500 has for the code. -/
abbrev failedEventRequestIsExplained : Rule (AmfSent "failed event request is explained") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩, ⟨"29.518", "5.3.2.2.4"⟩, ⟨"29.518", "5.3.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && !(x.failures eventFailures).isEmpty
  demands x := (x.failures eventFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "Event Subscribe" 501 "{\"cause\":\"UNSUPPORTED_EVENT_TYPE\"}" }
  broken := { sent := procedureAnswer "Event Unsubscribe for an AMF set" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedEventRequestIsExplained.watch : Watch failedEventRequestIsExplained where read := amfMessages "failed event request is explained"

/-! ## What the AMF does -/

/-- When there is none. -/
def singleReportIsNotRepeatedCases : List CommonDuty := [
  ⟨"sends a further notification of the events", [["the event reporting option is ONE_TIME", "the current status of the events was in the answer to the subscription"]]⟩]
/-- When a subscription wants one report, and the answer had the present state of the events, the AMF sends no notification of these events. -/
abbrev singleReportIsNotRepeated : Rule (AmfDeed "single report is not repeated") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue singleReportIsNotRepeatedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends a further notification of the events", told := [("the event reporting option is ONE_TIME", true), ("the current status of the events was in the answer to the subscription", true)], done := false }
  broken := { nfType := "AMF", deed := "sends a further notification of the events", told := [("the event reporting option is ONE_TIME", true), ("the current status of the events was in the answer to the subscription", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleReportIsNotRepeated.watch : Watch singleReportIsNotRepeated where read := amfDeeds "single report is not repeated"

/-- What is notified when. -/
def presentLocationIsNotifiedCases : List CommonDuty := [
  ⟨"sends an event notification with the current location of the UE", [["it created a subscription to the location of a UE", "the immediate flag is false or absent"]]⟩,
  ⟨"sends a subsequent notification of the location", [["it created a subscription to the location of a UE", "the immediate flag is false or absent", "the event reporting option is CONTINUOUS", "the location of the UE changes"], ["it created a subscription to the location of a UE", "the immediate flag is false or absent", "the event reporting option is PERIODIC", "the requested period elapses"]]⟩]
/-- After a subscription to the location without the immediate flag, the AMF notifies the present location of the UE. When the reports are continuous or periodic, this is the first notification, and others follow when the location changes or in each period. -/
abbrev presentLocationIsNotified : Rule (AmfDeed "present location is notified") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue presentLocationIsNotifiedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends an event notification with the current location of the UE", told := [("it created a subscription to the location of a UE", true), ("the immediate flag is false or absent", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a subsequent notification of the location", told := [("it created a subscription to the location of a UE", true), ("the immediate flag is false or absent", true), ("the event reporting option is CONTINUOUS", true), ("the location of the UE changes", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presentLocationIsNotified.watch : Watch presentLocationIsNotified where read := amfDeeds "present location is notified"

/-- When the first notification of the location has the last known one. -/
def lastLocationCases : List (List String) := [["the notification is the first one of a subscription to the location without the immediate flag", "the UE is in RM-REGISTERED and CM-IDLE over 3GPP access", "the UE does not respond to the paging"], ["the notification is the first one of a subscription to the location without the immediate flag", "the UE is in RM-REGISTERED over non-3GPP access"]]

/-- When the UE is idle over 3GPP access and does not answer the paging, or is registered over non-3GPP access, this first notification has the last known location, with an `ageOfLocationInformation` other than 0. -/
abbrev lastKnownLocationShowsItsAge : Rule (AmfSent "last known location shows its age") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.holds lastLocationCases && x.procedureIn ["Event Notify"]
  demands x := (placesIn ["reportList", "*", "location", "*", "ageOfLocationInformation"] x.json).any fun v => !["", "null", "0"].contains (plainText v)
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"LOCATION_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"supi\":\"imsi-123450000000001\",\"location\":{\"n3gaLocation\":{\"n3IwfId\":\"1\"},\"nrLocation\":{\"ageOfLocationInformation\":5}}}]}", told := [("the notification is the first one of a subscription to the location without the immediate flag", true), ("the UE is in RM-REGISTERED over non-3GPP access", true)] }
  broken := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"LOCATION_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"supi\":\"imsi-123450000000001\",\"location\":{\"n3gaLocation\":{\"n3IwfId\":\"1\"},\"nrLocation\":{\"ageOfLocationInformation\":0}}}]}", told := [("the notification is the first one of a subscription to the location without the immediate flag", true), ("the UE is in RM-REGISTERED over non-3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastKnownLocationShowsItsAge.watch : Watch lastKnownLocationShowsItsAge where read := amfMessages "last known location shows its age"

/-- How the UEs are chosen. -/
def sampleOfTheUesIsReportedCases : List CommonDuty := [
  ⟨"selects a random subset of the target UEs by the sampling ratio", [["the subscription has sampRatio", "the subscription has no partitioningCriteria"]]⟩,
  ⟨"applies the sampling ratio to the UEs determined by the partitioning criteria", [["the subscription has sampRatio", "the subscription has partitioningCriteria"]]⟩]
/-- With a sampling ratio, the AMF takes a random part of the UEs by this ratio and reports the events of these alone. With criteria to divide the UEs as well, it applies the ratio to the group of UEs that the criteria give. -/
abbrev sampleOfTheUesIsReported : Rule (AmfDeed "sample of the ues is reported") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue sampleOfTheUesIsReportedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "selects a random subset of the target UEs by the sampling ratio", told := [("the subscription has sampRatio", true), ("the subscription has no partitioningCriteria", true)], done := true }
  broken := { nfType := "AMF", deed := "applies the sampling ratio to the UEs determined by the partitioning criteria", told := [("the subscription has sampRatio", true), ("the subscription has partitioningCriteria", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sampleOfTheUesIsReported.watch : Watch sampleOfTheUesIsReported where read := amfDeeds "sample of the ues is reported"

/-- Which ones are not reported. -/
def otherUesAreNotReportedCases : List CommonDuty := [
  ⟨"reports the event of this UE", [["the subscription has sampRatio", "the UE is not in the selected subset"]]⟩]
/-- With a sampling ratio, the AMF does not report an event of a UE outside the part that it took. -/
abbrev otherUesAreNotReported : Rule (AmfDeed "other ues are not reported") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue otherUesAreNotReportedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "reports the event of this UE", told := [("the subscription has sampRatio", true), ("the UE is not in the selected subset", true)], done := false }
  broken := { nfType := "AMF", deed := "reports the event of this UE", told := [("the subscription has sampRatio", true), ("the UE is not in the selected subset", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherUesAreNotReported.watch : Watch otherUesAreNotReported where read := amfDeeds "other ues are not reported"

/-- What each value does. -/
def mutedEventsAreStoredCases : List CommonDuty := [
  ⟨"mutes the event notification and stores the available events", [["it supports the EneNA feature", "notifFlag is DEACTIVATE in the request to create the subscription"], ["it supports the EneNA feature", "notifFlag is DEACTIVATE in the request to modify the subscription", "the event notification is not muted"], ["it supports the EneNA feature", "notifFlag is RETRIEVAL in the request to modify the subscription", "the event notification is muted", "it has sent the stored events"]]⟩,
  ⟨"sends the stored events to the consumer", [["it supports the EneNA feature", "notifFlag is RETRIEVAL in the request to modify the subscription", "the event notification is muted"], ["it supports the EneNA feature", "notifFlag is ACTIVATE in the request to modify the subscription", "the event notification is muted"]]⟩,
  ⟨"stops muting the event notification", [["it supports the EneNA feature", "notifFlag is ACTIVATE in the request to modify the subscription", "the event notification is muted"]]⟩]
/-- What an AMF with the feature EneNA does with `notifFlag`. With `DEACTIVATE` in a new subscription, or in a change when the notifications are not muted, it mutes them and stores the events. When they are muted, `RETRIEVAL` has it send the stored events, mute again and store the next ones, and `ACTIVATE` has it send the stored events and mute no longer. -/
abbrev mutedEventsAreStored : Rule (AmfDeed "muted events are stored") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue mutedEventsAreStoredCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "mutes the event notification and stores the available events", told := [("it supports the EneNA feature", true), ("notifFlag is DEACTIVATE in the request to create the subscription", true)], done := true }
  broken := { nfType := "AMF", deed := "stops muting the event notification", told := [("it supports the EneNA feature", true), ("notifFlag is ACTIVATE in the request to modify the subscription", true), ("the event notification is muted", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mutedEventsAreStored.watch : Watch mutedEventsAreStored where read := amfDeeds "muted events are stored"

/-- When it compares them. -/
def mutingInstructionsShouldBeWeighedCases : List CommonDuty := [
  ⟨"evaluates the muting instructions against its local actions", [["it supports the EneNA feature", "it supports the ENAPH3 feature", "the request sets notifFlag to DEACTIVATE and has muting instructions", "local actions are configured"]]⟩]
/-- An AMF that also has ENAPH3 should compare the instructions for exceptions, in a request that turns the notifications off, with its local actions, if it has some. -/
abbrev mutingInstructionsShouldBeWeighed : Rule (AmfDeed "muting instructions should be weighed") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩, ⟨"29.518", "5.3.2.2.3"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue mutingInstructionsShouldBeWeighedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "evaluates the muting instructions against its local actions", told := [("it supports the EneNA feature", true), ("it supports the ENAPH3 feature", true), ("the request sets notifFlag to DEACTIVATE and has muting instructions", true), ("local actions are configured", true)], done := true }
  broken := { nfType := "AMF", deed := "evaluates the muting instructions against its local actions", told := [("it supports the EneNA feature", true), ("it supports the ENAPH3 feature", true), ("the request sets notifFlag to DEACTIVATE and has muting instructions", true), ("local actions are configured", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mutingInstructionsShouldBeWeighed.watch : Watch mutingInstructionsShouldBeWeighed where read := amfDeeds "muting instructions should be weighed"

/-- What is noted. -/
def synchronizedSubscriptionsAreMarkedCases : List CommonDuty := [
  ⟨"stores that the subscription is subject to the synchronization with the UDM", [["it and the UDM support the ESSYNC feature", "it created a subscription of the UDM", "the subscription is for one UE", "the subscription has reference identities"]]⟩,
  ⟨"includes eventSyncInd with the value true for the subscription in the UE context", [["the UE moves to another AMF", "the subscription is subject to the synchronization with the UDM"]]⟩]
/-- When both have the feature ESSYNC, the AMF notes that a subscription of the UDM to one UE, with reference identities, is to be synchronized with the UDM. When the UE goes to another AMF, the source AMF marks such subscriptions with `eventSyncInd` true in the context of the UE. -/
abbrev synchronizedSubscriptionsAreMarked : Rule (AmfDeed "synchronized subscriptions are marked") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue synchronizedSubscriptionsAreMarkedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "stores that the subscription is subject to the synchronization with the UDM", told := [("it and the UDM support the ESSYNC feature", true), ("it created a subscription of the UDM", true), ("the subscription is for one UE", true), ("the subscription has reference identities", true)], done := true }
  broken := { nfType := "AMF", deed := "includes eventSyncInd with the value true for the subscription in the UE context", told := [("the UE moves to another AMF", true), ("the subscription is subject to the synchronization with the UDM", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizedSubscriptionsAreMarked.watch : Watch synchronizedSubscriptionsAreMarked where read := amfDeeds "synchronized subscriptions are marked"

/-- What happens to the older one. -/
def conflictingSubscriptionIsTerminatedCases : List CommonDuty := [
  ⟨"terminates the existing subscription", [["it created a subscription to a trajectory or to an altitude", "the event configuration conflicts with an existing subscription"]]⟩,
  ⟨"sends an event subscription termination notification for the existing subscription", [["it created a subscription to a trajectory or to an altitude", "the event configuration conflicts with an existing subscription", "it supports the STEN feature", "the consumer requested the notification of the termination of the subscription"]]⟩]
/-- When a new subscription to a trajectory or to an altitude conflicts with one that exists, the AMF ends the older one. With the feature STEN, it tells this to the consumer of the older one, if that consumer asked to be told. -/
abbrev conflictingSubscriptionIsTerminated : Rule (AmfDeed "conflicting subscription is terminated") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue conflictingSubscriptionIsTerminatedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "terminates the existing subscription", told := [("it created a subscription to a trajectory or to an altitude", true), ("the event configuration conflicts with an existing subscription", true)], done := true }
  broken := { nfType := "AMF", deed := "sends an event subscription termination notification for the existing subscription", told := [("it created a subscription to a trajectory or to an altitude", true), ("the event configuration conflicts with an existing subscription", true), ("it supports the STEN feature", true), ("the consumer requested the notification of the termination of the subscription", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conflictingSubscriptionIsTerminated.watch : Watch conflictingSubscriptionIsTerminated where read := amfDeeds "conflicting subscription is terminated"

/-- What it has. -/
def conflictIsTheReasonGivenContents : List ProcedureContent := [
  ⟨"Event Notify", 0, [["the notification tells that a subscription was terminated because of a conflict"]], [], [], ["reportList", "*", "termReason"], ["CONFLICT_SUBSCRIPTION"]⟩]
/-- This notification has the reason `CONFLICT_SUBSCRIPTION`. -/
abbrev conflictIsTheReasonGiven : Rule (AmfSent "conflict is the reason given") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents conflictIsTheReasonGivenContents).isEmpty
  demands x := (x.contents conflictIsTheReasonGivenContents).all x.contains
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":7,\"reportList\":[{\"termReason\":\"CONFLICT_SUBSCRIPTION\"}]}", told := [("the notification tells that a subscription was terminated because of a conflict", true)] }
  broken := { sent := procedureAsk "Event Notify", told := [("the notification tells that a subscription was terminated because of a conflict", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conflictIsTheReasonGiven.watch : Watch conflictIsTheReasonGiven where read := amfMessages "conflict is the reason given"

/-- What it does. -/
def excludedMembersAreNotFollowedCases : List CommonDuty := [
  ⟨"stops monitoring the events of the UE", [["the UE was excluded from the group subscription"]]⟩,
  ⟨"sets the number of reports of the UE to the Maximum Number of Reports", [["the UE was excluded from the group subscription", "the subscription has a Maximum Number of Reports"]]⟩]
/-- When members of a group are excluded from a subscription, the AMF stops following their events; if there is a maximum number of reports, it sets the number of reports of these UEs to this maximum. -/
abbrev excludedMembersAreNotFollowed : Rule (AmfDeed "excluded members are not followed") where
  sources := [⟨"29.518", "5.3.2.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue excludedMembersAreNotFollowedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "stops monitoring the events of the UE", told := [("the UE was excluded from the group subscription", true)], done := true }
  broken := { nfType := "AMF", deed := "sets the number of reports of the UE to the Maximum Number of Reports", told := [("the UE was excluded from the group subscription", true), ("the subscription has a Maximum Number of Reports", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedMembersAreNotFollowed.watch : Watch excludedMembersAreNotFollowed where read := amfDeeds "excluded members are not followed"

/-! ## Notifications -/

/-- The occasions. -/
def eventNoticesHaveTheirOccasionsCases : List CommonDuty := [
  ⟨"sends a notification with Notify", [["an event of the subscription has taken place", "notifications are not muted"], ["the AMF of the UE changes in a mobility procedure", "the subscription identity changes for a subscription to one UE"], ["the AMF of the UE changes in a mobility procedure", "a new subscription identity is additionally created for a group subscription"], ["it terminates the subscription", "the consumer requested the notification of the termination of the subscription"]]⟩]
/-- The AMF sends a notification when an event of the subscription happens; when the AMF of a UE changes, if the subscription to this one UE gets another identity, or a new one is created beside a subscription to a group; and when it ends the subscription, if the consumer asked to be told. -/
abbrev eventNoticesHaveTheirOccasions : Rule (AmfDeed "event notices have their occasions") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue eventNoticesHaveTheirOccasionsCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends a notification with Notify", told := [("an event of the subscription has taken place", true), ("notifications are not muted", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a notification with Notify", told := [("an event of the subscription has taken place", true), ("notifications are not muted", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventNoticesHaveTheirOccasions.watch : Watch eventNoticesHaveTheirOccasions where read := amfDeeds "event notices have their occasions"

/-- When there is none. -/
def unaskedTerminationIsNotToldCases : List CommonDuty := [
  ⟨"sends a notification that the subscription is terminated", [["the consumer did not request the notification of the termination of the subscription"]]⟩]
/-- When the consumer did not ask to be told of it, the AMF sends no notification that it ends the subscription. -/
abbrev unaskedTerminationIsNotTold : Rule (AmfDeed "unasked termination is not told") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue unaskedTerminationIsNotToldCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends a notification that the subscription is terminated", told := [("the consumer did not request the notification of the termination of the subscription", true)], done := false }
  broken := { nfType := "AMF", deed := "sends a notification that the subscription is terminated", told := [("the consumer did not request the notification of the termination of the subscription", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unaskedTerminationIsNotTold.watch : Watch unaskedTerminationIsNotTold where read := amfDeeds "unasked termination is not told"

/-- What it has. -/
def eventNoticeHasItsContentContents : List ProcedureContent := [
  ⟨"Event Notify", 0, [["the notification reports an event of the subscription"]], [], [], ["notifyCorrelationId"], []⟩,
  ⟨"Event Notify", 0, [["the notification reports an event of the subscription"]], [], [], ["reportList", "*", "type"], []⟩]
/-- The notification of an event has the correlation identity that the consumer gave and the type of each event that happened. -/
abbrev eventNoticeHasItsContent : Rule (AmfSent "event notice has its content") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents eventNoticeHasItsContentContents).isEmpty
  demands x := (x.contents eventNoticeHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":7,\"reportList\":[{\"type\":\"TIMEZONE_REPORT\"}]}", told := [("the notification reports an event of the subscription", true)] }
  broken := { sent := procedureAsk "Event Notify", told := [("the notification reports an event of the subscription", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventNoticeHasItsContent.watch : Watch eventNoticeHasItsContent where read := amfMessages "event notice has its content"

/-- When it is there. -/
def referenceIdentityIsInTheReportContents : List ProcedureContent := [
  ⟨"Event Notify", 0, [["the notification reports an event of the subscription", "the event has a reference identity in the subscription"]], [], [], ["reportList", "*", "refId"], []⟩]
/-- When the consumer gave a reference identity for the event, its report has it. -/
abbrev referenceIdentityIsInTheReport : Rule (AmfSent "reference identity is in the report") where
  sources := [⟨"29.518", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents referenceIdentityIsInTheReportContents).isEmpty
  demands x := (x.contents referenceIdentityIsInTheReportContents).all x.contains
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":7,\"reportList\":[{\"type\":\"TIMEZONE_REPORT\",\"refId\":{\"x\":1}}]}", told := [("the notification reports an event of the subscription", true), ("the event has a reference identity in the subscription", true)] }
  broken := { sent := procedureAsk "Event Notify", told := [("the notification reports an event of the subscription", true), ("the event has a reference identity in the subscription", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceIdentityIsInTheReport.watch : Watch referenceIdentityIsInTheReport where read := amfMessages "reference identity is in the report"

/-- A notification that a new subscription was created beside one to a group has the time when the new one ends. -/
abbrev addedSubscriptionTellsItsExpiry : Rule (AmfSent "added subscription tells its expiry") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.procedureIn ["Event Notify"] && (placesIn ["reportList", "*", "type"] x.json).any (plainText · == "SUBSCRIPTION_ID_ADDITION")
  demands x := (placesIn ["reportList", "*"] x.json).all fun r => textAt r "type" != some "SUBSCRIPTION_ID_ADDITION" || r.has "expiry"
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"SUBSCRIPTION_ID_ADDITION\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"subscriptionId\":\"http://a/s8\",\"expiry\":\"2026-01-03T00:00:00Z\"}]}" }
  broken := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":\"7\",\"reportList\":[{\"type\":\"SUBSCRIPTION_ID_ADDITION\",\"state\":{\"active\":true},\"timeStamp\":\"2026-01-02T00:00:00Z\",\"subscriptionId\":\"http://a/s8\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addedSubscriptionTellsItsExpiry.watch : Watch addedSubscriptionTellsItsExpiry where read := amfMessages "added subscription tells its expiry"

/-- The code of success. -/
def simpleNoticesAreAcknowledgedCodes : List ProcedureAnswer := [
  ⟨"Event Notify", [[]], [], [204]⟩,
  ⟨"UEReachabilityInfoNotify", [[]], [], [204]⟩,
  ⟨"Location EventNotify", [[]], [], [204]⟩]
/-- A consumer that accepts a notification of an event, of the reachability of UEs or of a location answers 204. -/
abbrev simpleNoticesAreAcknowledged : Rule (AmfSent "simple notices are acknowledged") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩, ⟨"29.518", "5.4.2.5.1"⟩, ⟨"29.518", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isSuccess && !(x.answers simpleNoticesAreAcknowledgedCodes).isEmpty
  demands x := (x.answers simpleNoticesAreAcknowledgedCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "Event Notify" 204 }
  broken := { sent := procedureAnswer "Location EventNotify" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def simpleNoticesAreAcknowledged.watch : Watch simpleNoticesAreAcknowledged where read := amfMessages "simple notices are acknowledged"

/-- The operations of this rule. -/
def simpleAcknowledgementHasNoContentOperations : List String := ["Event Notify", "UEReachabilityInfoNotify", "Location EventNotify"]
/-- The answer 204 to such a notification has no content. -/
abbrev simpleAcknowledgementHasNoContent : Rule (AmfSent "simple acknowledgement has no content") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩, ⟨"29.518", "5.4.2.5.1"⟩, ⟨"29.518", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isSuccess && x.status != 200 && x.procedureIn simpleAcknowledgementHasNoContentOperations
  demands x := x.sent.body.isEmpty
  respected := { sent := procedureAnswer "Event Notify" 204 }
  broken := { sent := procedureAnswer "Location EventNotify" 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def simpleAcknowledgementHasNoContent.watch : Watch simpleAcknowledgementHasNoContent where read := amfMessages "simple acknowledgement has no content"

/-- A consumer that does not accept such a notification answers with a code that says so, of the classes 3xx to 5xx. -/
abbrev refusedSimpleNoticeHasAnErrorCode : Rule (AmfSent "refused simple notice has an error code") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩, ⟨"29.518", "5.4.2.5.1"⟩, ⟨"29.518", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !x.isRequest && x.is isRefused && x.procedureIn simpleAcknowledgementHasNoContentOperations
  demands x := 300 ≤ x.status
  respected := { sent := procedureAnswer "Event Notify" 403 "{\"cause\":\"MODIFICATION_NOT_ALLOWED\"}", told := [(isRefused, true)] }
  broken := { sent := procedureAnswer "Event Notify" 200, told := [(isRefused, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedSimpleNoticeHasAnErrorCode.watch : Watch refusedSimpleNoticeHasAnErrorCode where read := amfMessages "refused simple notice has an error code"

/-- An answer with an error code to such a notification should also say more about the error. -/
abbrev refusedSimpleNoticeShouldBeExplained : Rule (AmfSent "refused simple notice should be explained") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩, ⟨"29.518", "5.4.2.5.1"⟩, ⟨"29.518", "5.5.2.3.1"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.byNf && 400 ≤ x.status && x.procedureIn simpleAcknowledgementHasNoContentOperations
  demands x := x.json.isObject && ["cause", "detail", "title", "type", "invalidParams"].any x.json.has
  respected := { sent := procedureAnswer "Event Notify" 403 "{\"cause\":\"MODIFICATION_NOT_ALLOWED\"}" }
  broken := { sent := procedureAnswer "Location EventNotify" 403 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedSimpleNoticeShouldBeExplained.watch : Watch refusedSimpleNoticeShouldBeExplained where read := amfMessages "refused simple notice should be explained"

/-- When it ends. -/
def unknownSubscriptionShouldEndCases : List CommonDuty := [
  ⟨"terminates the subscription", [["the consumer answered a notification with 400 and RESOURCE_CONTEXT_NOT_FOUND"], ["the consumer answered a notification with 404"]]⟩]
/-- When the consumer answers a notification with 400 and `RESOURCE_CONTEXT_NOT_FOUND`, or with 404, the AMF should take the subscription as no longer valid and end it. -/
abbrev unknownSubscriptionShouldEnd : Rule (AmfDeed "unknown subscription should end") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue unknownSubscriptionShouldEndCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "terminates the subscription", told := [("the consumer answered a notification with 400 and RESOURCE_CONTEXT_NOT_FOUND", true)], done := true }
  broken := { nfType := "AMF", deed := "terminates the subscription", told := [("the consumer answered a notification with 400 and RESOURCE_CONTEXT_NOT_FOUND", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownSubscriptionShouldEnd.watch : Watch unknownSubscriptionShouldEnd where read := amfDeeds "unknown subscription should end"

/-- Who is told. -/
def intermediaryLearnsOfTheEndCases : List CommonDuty := [
  ⟨"sends a notification of the termination to the NF that created the subscription", [["the consumer answered a notification with 400 and RESOURCE_CONTEXT_NOT_FOUND", "it terminates the subscription", "the subscription was created on behalf of another NF", "it supports the STEN feature", "the consumer requested the notification of the termination of the subscription"], ["the consumer answered a notification with 404", "it terminates the subscription", "the subscription was created on behalf of another NF", "it supports the STEN feature", "the consumer requested the notification of the termination of the subscription"]]⟩]
/-- When the AMF ends a subscription for this reason, it tells the network function that had created it for another one, if it has the feature STEN and that function asked to be told. -/
abbrev intermediaryLearnsOfTheEnd : Rule (AmfDeed "intermediary learns of the end") where
  sources := [⟨"29.518", "5.3.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue intermediaryLearnsOfTheEndCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends a notification of the termination to the NF that created the subscription", told := [("the consumer answered a notification with 400 and RESOURCE_CONTEXT_NOT_FOUND", true), ("it terminates the subscription", true), ("the subscription was created on behalf of another NF", true), ("it supports the STEN feature", true), ("the consumer requested the notification of the termination of the subscription", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a notification of the termination to the NF that created the subscription", told := [("the consumer answered a notification with 400 and RESOURCE_CONTEXT_NOT_FOUND", true), ("it terminates the subscription", true), ("the subscription was created on behalf of another NF", true), ("it supports the STEN feature", true), ("the consumer requested the notification of the termination of the subscription", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediaryLearnsOfTheEnd.watch : Watch intermediaryLearnsOfTheEnd where read := amfDeeds "intermediary learns of the end"

/-! ## Synchronization with the UDM -/

/-- When it may be started. -/
def synchronizationMayBeStartedCases : List CommonDuty := [
  ⟨"initiates the synchronization of the event subscriptions with the UDM", [["it and the UDM support the ESSYNC feature", "the UE registers in a mobility procedure from EPS to 5GS", "subscriptions from the UDM to events of this UE are in the UE context"]]⟩,
  ⟨"sends a notification with the event subscription information to the subscription change notification URI", [["it and the UDM support the ESSYNC feature", "the UE registers in a mobility procedure from EPS to 5GS", "subscriptions from the UDM to events of this UE are in the UE context", "no change of a subscription has to be notified"]]⟩]
/-- When both have the feature ESSYNC, the AMF may synchronize the subscriptions of one UE with the UDM when the UE comes from EPS, if the context of the UE has subscriptions of the UDM to this UE. When no change of a subscription has to be notified, such as when the UE comes back to the same AMF, it may send a notification for this to the URI for changes. -/
abbrev synchronizationMayBeStarted : Rule (AmfDeed "synchronization may be started") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue synchronizationMayBeStartedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "initiates the synchronization of the event subscriptions with the UDM", told := [("it and the UDM support the ESSYNC feature", true), ("the UE registers in a mobility procedure from EPS to 5GS", true), ("subscriptions from the UDM to events of this UE are in the UE context", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a notification with the event subscription information to the subscription change notification URI", told := [("it and the UDM support the ESSYNC feature", true), ("the UE registers in a mobility procedure from EPS to 5GS", true), ("subscriptions from the UDM to events of this UE are in the UE context", true), ("no change of a subscription has to be notified", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizationMayBeStarted.watch : Watch synchronizationMayBeStarted where read := amfDeeds "synchronization may be started"

/-- When there is none. -/
def synchronizationNeedsItsFeatureCases : List CommonDuty := [
  ⟨"initiates the synchronization of the event subscriptions with the UDM", [["it or the UDM does not support the ESSYNC feature"], ["no subscription from the UDM to events of this UE is in the UE context"]]⟩]
/-- The AMF does not start this synchronization when it or the UDM does not have the feature, nor when the context of the UE has no such subscription. -/
abbrev synchronizationNeedsItsFeature : Rule (AmfDeed "synchronization needs its feature") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue synchronizationNeedsItsFeatureCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "initiates the synchronization of the event subscriptions with the UDM", told := [("it or the UDM does not support the ESSYNC feature", true)], done := false }
  broken := { nfType := "AMF", deed := "initiates the synchronization of the event subscriptions with the UDM", told := [("it or the UDM does not support the ESSYNC feature", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizationNeedsItsFeature.watch : Watch synchronizationNeedsItsFeature where read := amfDeeds "synchronization needs its feature"

/-- What it has. -/
def synchronizationHasItsInformationContents : List ProcedureContent := [
  ⟨"Event Notify", 0, [["the AMF synchronizes the event subscriptions of the UE with the UDM"]], [], [], ["eventSubsSyncInfo", "subscriptionList"], []⟩]
/-- The notification with which the AMF synchronizes has the information about the subscriptions, `eventSubsSyncInfo`. -/
abbrev synchronizationHasItsInformation : Rule (AmfSent "synchronization has its information") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents synchronizationHasItsInformationContents).isEmpty
  demands x := (x.contents synchronizationHasItsInformationContents).all x.contains
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":7,\"eventSubsSyncInfo\":{\"subscriptionList\":[{\"subId\":\"http://amf1.example.com/s7\",\"notifyCorrelationId\":7,\"refIdList\":[5]}]}}", told := [("the AMF synchronizes the event subscriptions of the UE with the UDM", true)] }
  broken := { sent := procedureAsk "Event Notify", told := [("the AMF synchronizes the event subscriptions of the UE with the UDM", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizationHasItsInformation.watch : Watch synchronizationHasItsInformation where read := amfMessages "synchronization has its information"

/-- What it then lacks. -/
def synchronizationAloneHasNoReportContents : List ProcedureContent := [
  ⟨"Event Notify", 0, [["the AMF synchronizes the event subscriptions of the UE with the UDM", "no change of a subscription has to be notified"]], [], [], ["reportList"], []⟩]
/-- When no change of a subscription has to be notified, this notification has no event report. -/
abbrev synchronizationAloneHasNoReport : Rule (AmfSent "synchronization alone has no report") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents synchronizationAloneHasNoReportContents).isEmpty
  demands x := (x.contents synchronizationAloneHasNoReportContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":7,\"eventSubsSyncInfo\":{\"subscriptionList\":[{\"subId\":\"http://amf1.example.com/s7\",\"notifyCorrelationId\":7,\"refIdList\":[5]}]}}", told := [("the AMF synchronizes the event subscriptions of the UE with the UDM", true), ("no change of a subscription has to be notified", true)] }
  broken := { sent := procedureAsk "Event Notify" "{\"reportList\":{\"x\":1}}", told := [("the AMF synchronizes the event subscriptions of the UE with the UDM", true), ("no change of a subscription has to be notified", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizationAloneHasNoReport.watch : Watch synchronizationAloneHasNoReport where read := amfMessages "synchronization alone has no report"

/-- For each subscription, this information has its URI at the AMF, its correlation identity and the reference identities of its events. -/
abbrev synchronizedSubscriptionIsDescribed : Rule (AmfSent "synchronized subscription is described") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.procedureIn ["Event Notify"] && x.shows (["eventSubsSyncInfo", "subscriptionList"], "")
  demands x := (placesIn ["eventSubsSyncInfo", "subscriptionList", "*"] x.json).all fun e => e.has "subId" && e.has "notifyCorrelationId" && e.has "refIdList"
  respected := { sent := procedureAsk "Event Notify" "{\"eventSubsSyncInfo\":{\"subscriptionList\":[{\"subId\":\"http://a/s7\",\"notifyCorrelationId\":\"7\",\"refIdList\":[5]}]}}" }
  broken := { sent := procedureAsk "Event Notify" "{\"eventSubsSyncInfo\":{\"subscriptionList\":[{\"subId\":\"http://a/s7\",\"refIdList\":[5]}]}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizedSubscriptionIsDescribed.watch : Watch synchronizedSubscriptionIsDescribed where read := amfMessages "synchronized subscription is described"

/-- When it may be there. -/
def oldSubscriptionUriMayBeToldContents : List ProcedureContent := [
  ⟨"Event Notify", 0, [["the AMF synchronizes the event subscriptions of the UE with the UDM", "the subscription identity changed during the mobility procedure"]], [], [], ["eventSubsSyncInfo", "subscriptionList", "*", "oldSubId"], []⟩]
/-- It may also have the URI of the subscription at the source AMF, when the identity changed in the mobility procedure. -/
abbrev oldSubscriptionUriMayBeTold : Rule (AmfSent "old subscription uri may be told") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents oldSubscriptionUriMayBeToldContents).isEmpty
  demands x := (x.contents oldSubscriptionUriMayBeToldContents).all x.contains
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":7,\"eventSubsSyncInfo\":{\"subscriptionList\":[{\"subId\":\"http://amf1.example.com/s7\",\"notifyCorrelationId\":7,\"refIdList\":[5],\"oldSubId\":{\"x\":1}}]}}", told := [("the AMF synchronizes the event subscriptions of the UE with the UDM", true), ("the subscription identity changed during the mobility procedure", true)] }
  broken := { sent := procedureAsk "Event Notify", told := [("the AMF synchronizes the event subscriptions of the UE with the UDM", true), ("the subscription identity changed during the mobility procedure", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldSubscriptionUriMayBeTold.watch : Watch oldSubscriptionUriMayBeTold where read := amfMessages "old subscription uri may be told"

/-- When it is not there. -/
def unchangedSubscriptionHasNoOldUriContents : List ProcedureContent := [
  ⟨"Event Notify", 0, [["the AMF synchronizes the event subscriptions of the UE with the UDM", "no subscription identity changed during the mobility procedure"]], [], [], ["eventSubsSyncInfo", "subscriptionList", "*", "oldSubId"], []⟩]
/-- When the identity of the subscription did not change, this information has no earlier URI. -/
abbrev unchangedSubscriptionHasNoOldUri : Rule (AmfSent "unchanged subscription has no old uri") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents unchangedSubscriptionHasNoOldUriContents).isEmpty
  demands x := (x.contents unchangedSubscriptionHasNoOldUriContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "Event Notify" "{\"notifyCorrelationId\":7,\"eventSubsSyncInfo\":{\"subscriptionList\":[{\"subId\":\"http://amf1.example.com/s7\",\"notifyCorrelationId\":7,\"refIdList\":[5]}]}}", told := [("the AMF synchronizes the event subscriptions of the UE with the UDM", true), ("no subscription identity changed during the mobility procedure", true)] }
  broken := { sent := procedureAsk "Event Notify" "{\"eventSubsSyncInfo\":{\"subscriptionList\":[{\"oldSubId\":{\"x\":1}}]}}", told := [("the AMF synchronizes the event subscriptions of the UE with the UDM", true), ("no subscription identity changed during the mobility procedure", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unchangedSubscriptionHasNoOldUri.watch : Watch unchangedSubscriptionHasNoOldUri where read := amfMessages "unchanged subscription has no old uri"

/-- What is left out. -/
def onlySynchronizedSubscriptionsAreToldCases : List CommonDuty := [
  ⟨"includes the subscription in the event subscription information", [["the subscription is not active"], ["the subscription is not subject to the synchronization with the UDM"]]⟩]
/-- This information has no subscription that is not active, or that is not to be synchronized with the UDM. -/
abbrev onlySynchronizedSubscriptionsAreTold : Rule (AmfDeed "only synchronized subscriptions are told") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue onlySynchronizedSubscriptionsAreToldCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "includes the subscription in the event subscription information", told := [("the subscription is not active", true)], done := false }
  broken := { nfType := "AMF", deed := "includes the subscription in the event subscription information", told := [("the subscription is not active", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlySynchronizedSubscriptionsAreTold.watch : Watch onlySynchronizedSubscriptionsAreTold where read := amfDeeds "only synchronized subscriptions are told"

/-- What the UDM does. -/
def udmBringsSubscriptionsInLineCases : List CommonDuty := [
  ⟨"compares the active event subscriptions of the AMF with its own by reference identity and correlation identity", [["it received event subscription information from the AMF"]]⟩,
  ⟨"subscribes to the event at the AMF", [["it received event subscription information from the AMF", "an event to be detected by the AMF does not exist in the AMF"]]⟩,
  ⟨"unsubscribes from the event at the AMF", [["it received event subscription information from the AMF", "an event of the AMF does not exist in the UDM"]]⟩]
/-- The UDM compares the active subscriptions of the AMF with its own, by their reference identities and correlation identity. It subscribes to an event that the AMF is to detect and does not have, with a new subscription or a change of one; and it ends, or takes out of a subscription, an event that the AMF has and the UDM does not. -/
abbrev udmBringsSubscriptionsInLine : Rule (AmfDeed "udm brings subscriptions in line") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && ["UDM"].contains x.nfType && x.isDue udmBringsSubscriptionsInLineCases
  demands x := x.done
  respected := { nfType := "UDM", deed := "compares the active event subscriptions of the AMF with its own by reference identity and correlation identity", told := [("it received event subscription information from the AMF", true)], done := true }
  broken := { nfType := "UDM", deed := "unsubscribes from the event at the AMF", told := [("it received event subscription information from the AMF", true), ("an event of the AMF does not exist in the UDM", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmBringsSubscriptionsInLine.watch : Watch udmBringsSubscriptionsInLine where read := amfDeeds "udm brings subscriptions in line"

/-- What the AMF may do. -/
def udmMayBeAskedToSubscribeAgainCases : List CommonDuty := [
  ⟨"requires the UDM to subscribe again to the stored event exposure subscriptions", [["synchronization of the event subscriptions with the UDM is required", "it or the UDM does not support the ESSYNC feature"]]⟩]
/-- When such a synchronization is needed and one of the two, or both, lack the feature, the AMF may ask the UDM to subscribe again to the events that it has stored. -/
abbrev udmMayBeAskedToSubscribeAgain : Rule (AmfDeed "udm may be asked to subscribe again") where
  sources := [⟨"29.518", "5.3.2.4.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue udmMayBeAskedToSubscribeAgainCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "requires the UDM to subscribe again to the stored event exposure subscriptions", told := [("synchronization of the event subscriptions with the UDM is required", true), ("it or the UDM does not support the ESSYNC feature", true)], done := true }
  broken := { nfType := "AMF", deed := "requires the UDM to subscribe again to the stored event exposure subscriptions", told := [("synchronization of the event subscriptions with the UDM is required", true), ("it or the UDM does not support the ESSYNC feature", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayBeAskedToSubscribeAgain.watch : Watch udmMayBeAskedToSubscribeAgain where read := amfDeeds "udm may be asked to subscribe again"

end FiveG.Amf
