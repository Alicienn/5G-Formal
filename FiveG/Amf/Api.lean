import FiveG.Amf.Communication
import FiveG.Sbi.Statuses
import FiveG.Sbi.Notifications
import FiveG.Nssf.Api

/-! What all the messages of the communication service of the AMF have in common: operations with their methods and URIs, the identity of the UE in them, bodies, success, and redirections (29.518 6.1.1, 6.1.3, 6.1.5, 6.1.10). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment fitsPath)
open FiveG.CommonData

/-! ## Methods and URIs -/

/-- What a node wants, and the operation for it.
From: 29.518 6.1.3.1, 29.518 6.1.3.2.4.1, 29.518 6.1.5.1 -/
def commPurposes : List (String × CommOp) := [
  ("a UE context has to be created in another AMF", .createContext), ("an existing UE context has to be released in another AMF", .releaseContext), ("EPS bearer identities have to be assigned, or their mapping to an ARP updated", .assignEbi),
  ("an existing UE context has to go from the old AMF to the new AMF", .transferContext), ("the source AMF has to learn the status of the registration at the target AMF", .updateRegistration), ("an existing UE context has to be relocated to a new AMF", .relocateContext),
  ("the relocation of a UE context has to be cancelled", .cancelRelocation), ("an N1 message has to reach a UE, or N2 information about it the access network", .transferMessage), ("the N1 messages or the N2 information of a UE are wanted in notifications", .subscribeMessages),
  ("the notifications of N1 messages and N2 information of a UE are no longer wanted", .unsubscribeMessages), ("changes of the status of the AMF are wanted in notifications", .subscribeStatus), ("an existing subscription to the status of the AMF has to be replaced", .replaceStatus),
  ("the notifications of the status of the AMF are no longer wanted", .unsubscribeStatus), ("N2 information that belongs to no UE has to reach nodes of the access network", .transferNonUe), ("N2 information that belongs to no UE is wanted in notifications", .subscribeNonUe),
  ("the notifications of N2 information that belongs to no UE are no longer wanted", .unsubscribeNonUe), ("a consumer has to learn a change of the status of the AMF", .notifyStatus), ("a consumer has to receive N2 information that belongs to no UE", .notifyNonUe),
  ("a consumer has to receive an N1 message of a UE", .notifyN1), ("a consumer has to receive N2 information about a UE", .notifyN2), ("a consumer has to learn that the N1 or N2 message that it sent could not be delivered", .notifyFailure)]
example : commPurposes.map (·.2) = CommOp.all := by decide +kernel
def commPurposesOf {a : String} (x : AmfSent a) : List (String × CommOp) := commPurposes.filter fun (c, _) => x.is c

/-- A request of the communication service is for the operation that serves what the node wants (`commPurposes`): one operation each to create, release, transfer and relocate the context of a UE, to cancel the relocation, to tell the source AMF the status of the registration, to assign EPS bearer identities, to transfer an N1 or N2 message of a UE or N2 information of no UE, to subscribe to such messages or to the status of the AMF, to replace or end a subscription, and for each notification. -/
abbrev commOperationsServeTheirPurpose : Rule (AmfSent "comm operations serve their purpose") where
  sources := [⟨"29.518", "6.1.3.1"⟩, ⟨"29.518", "6.1.3.2.4.1"⟩, ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩,
    ⟨"29.518", "6.1.3.8.4.1"⟩, ⟨"29.518", "6.1.3.8.4.2.1"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩, ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩,
    ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && x.op.isSome && !(commPurposesOf x).isEmpty
  demands x := (commPurposesOf x).any fun (_, o) => x.opIn [o]
  respected := { sent := commAsk .unsubscribeStatus, told := [("the notifications of the status of the AMF are no longer wanted", true)] }
  broken := { sent := commAsk .unsubscribeStatus, told := [("an existing subscription to the status of the AMF has to be replaced", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commOperationsServeTheirPurpose.watch : Watch commOperationsServeTheirPurpose where read := amfMessages "comm operations serve their purpose"

/-- Where a consumer gave the URI of a notification: the operation of the exchange, and the attribute of its request.
From: 29.518 6.1.5.1, 29.518 6.1.6.2.41 -/
def callbackSources : List (CommOp × CommOp × String) := [(.notifyStatus, .subscribeStatus, "amfStatusUri"), (.notifyStatus, .replaceStatus, "amfStatusUri"), (.notifyNonUe, .subscribeNonUe, "n2NotifyCallbackUri"), (.notifyN1, .subscribeMessages, "n1NotifyCallbackUri"),
  (.notifyN2, .subscribeMessages, "n2NotifyCallbackUri"), (.notifyN2, .createContext, "n2NotifyUri"), (.notifyFailure, .transferMessage, "n1n2FailureTxfNotifURI")]
/-- The operation of the exchange on which this one rests. -/
def opBefore {a : String} (x : AmfSent a) : Option CommOp := x.follows.bind fun t => (commService.opOf t.request []).bind CommOp.ofName
/-- The URIs that the consumer gave for a notification of this operation, in the exchange before; for N1 messages also the one in its profile at the NRF. -/
def callbackUris {a : String} (x : AmfSent a) (o : CommOp) : List String := (callbackSources.filterMap fun (n, b, k) => if n == o && opBefore x == some b then x.follows.bind fun t => textAt (Nrf.rootJson t.request.headers t.request.body) k else none) ++
  (if o == .notifyN1 then x.known "callback URI for N1 messages in the NF profile" else [])
/-- The request has the method of its operation and the path of its resource; for a notification, the path of a callback URI that the consumer gave, when one is known. -/
def fitsCommOp {a : String} (x : AmfSent a) (o : CommOp) : Bool := x.request.method == o.row.method && if o.isNotification then
  (callbackUris x o).isEmpty || (callbackUris x o).any fun u => (Http.Uri.read u).any fun v => v.path == x.request.path else commService.hasPath o.row x.request.path

/-- A request of the communication service has the method and the URI of its operation (`commRows`, `fitsCommOp`): behind `namf-comm` and the version, the path of the resource in the table of resources, with the name of the custom operation where there is one. A notification is a POST on the URI that the consumer gave for it (`callbackSources`): in its subscription, in the request to create the context of the UE, or, for the failure of a transfer, in the request for this transfer; for N1 messages, the URI may come from the NF profile at the NRF. -/
abbrev commOperationsHaveTheirMethodAndUri : Rule (AmfSent "comm operations have their method and uri") where
  sources := [⟨"29.518", "6.1.1"⟩, ⟨"29.518", "6.1.3.1"⟩, ⟨"29.518", "6.1.3.2.2"⟩, ⟨"29.518", "6.1.3.2.4.1"⟩, ⟨"29.518", "6.1.3.5.2"⟩, ⟨"29.518", "6.1.3.6.2"⟩, ⟨"29.518", "6.1.3.7.2"⟩, ⟨"29.518", "6.1.3.8.2"⟩,
    ⟨"29.518", "6.1.3.8.4.1"⟩, ⟨"29.518", "6.1.3.8.4.2.1"⟩, ⟨"29.518", "6.1.3.9.2"⟩, ⟨"29.518", "6.1.3.10.2"⟩, ⟨"29.518", "6.1.5.1"⟩, ⟨"29.518", "6.1.5.2.1"⟩, ⟨"29.518", "6.1.5.2.2"⟩, ⟨"29.518", "6.1.5.3.1"⟩,
    ⟨"29.518", "6.1.5.3.2"⟩, ⟨"29.518", "6.1.5.4.1"⟩, ⟨"29.518", "6.1.5.4.2"⟩, ⟨"29.518", "6.1.5.5.1"⟩, ⟨"29.518", "6.1.5.5.2"⟩, ⟨"29.518", "6.1.5.6.1"⟩, ⟨"29.518", "6.1.5.6.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && (x.intent.bind CommOp.ofName).isSome
  demands x := (x.intent.bind CommOp.ofName).any (fitsCommOp x)
  respected := { sent := commAsk .notifyStatus "{\"amfStatusInfoList\":[]}", intent := some "AMFStatusChangeNotify", follows := some (commTurn .subscribeStatus "{\"amfStatusUri\":\"https://smf1.example.com/notify/7\",\"guamiList\":[]}" 201 "{}") }
  broken := { sent := commAsk .notifyStatus "{\"amfStatusInfoList\":[]}", intent := some "AMFStatusChangeNotify", follows := some (commTurn .subscribeStatus "{\"amfStatusUri\":\"https://smf1.example.com/notify/8\",\"guamiList\":[]}" 201 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commOperationsHaveTheirMethodAndUri.watch : Watch commOperationsHaveTheirMethodAndUri where read := amfMessages "comm operations have their method and uri"

/-- A request to the communication service is for a method or a custom operation that the tables give for its resource (`commRows`). There is no custom operation on the two collections of subscriptions to messages nor on their individual subscriptions, no standard method on the collection of N2 messages of no UE, and no custom operation without a resource. OPTIONS, which serves HTTP itself, is not judged. -/
abbrev commResourcesHaveOnlyTheirOperations : Rule (AmfSent "comm resources have only their operations") where
  sources := [⟨"29.518", "6.1.3.1"⟩, ⟨"29.518", "6.1.3.3.4"⟩, ⟨"29.518", "6.1.3.4.4"⟩, ⟨"29.518", "6.1.3.8.3"⟩, ⟨"29.518", "6.1.3.9.4"⟩, ⟨"29.518", "6.1.3.10.4"⟩, ⟨"29.518", "6.1.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && (afterSegment commService.api x.request.path).isSome && x.request.method != "OPTIONS"
  demands x := (commService.opOf x.request []).isSome
  respected := { sent := commAsk .unsubscribeNonUe }
  broken := { sent := { commAsk .unsubscribeNonUe with request := { (commAsk .unsubscribeNonUe).request with method := "POST" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commResourcesHaveOnlyTheirOperations.watch : Watch commResourcesHaveOnlyTheirOperations where read := amfMessages "comm resources have only their operations"

/-- In the URI of a request to this service, the name `namf-comm` is followed by the version `v1`. -/
abbrev commApiHasItsVersion : Rule (AmfSent "comm api has its version") where
  sources := [⟨"29.518", "6.1.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && (afterSegment commService.api x.request.path).isSome
  demands x := (afterSegment commService.api x.request.path).any fun r => r.head? == some "v1"
  respected := { sent := commAsk .unsubscribeStatus }
  broken := { sent := { commAsk .unsubscribeStatus with request := { (commAsk .unsubscribeStatus).request with path := ["namf-comm", "v2", "subscriptions", "s7"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commApiHasItsVersion.watch : Watch commApiHasItsVersion where read := amfMessages "comm api has its version"

/-- The requests to create the context of a UE and to create, replace or end a subscription to the status of the AMF have no query parameters. -/
abbrev someCommRequestsHaveNoQuery : Rule (AmfSent "some comm requests have no query") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.createContext, .subscribeStatus, .replaceStatus, .unsubscribeStatus] && x.byNf
  demands x := x.request.query.isNone
  respected := { sent := commAsk .unsubscribeStatus }
  broken := { sent := { commAsk .unsubscribeStatus with request := { (commAsk .unsubscribeStatus).request with query := some "all=true" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someCommRequestsHaveNoQuery.watch : Watch someCommRequestsHaveNoQuery where read := amfMessages "some comm requests have no query"

/-- The path in the Location header of the answer on which the message rests. -/
def placeBefore {a : String} (x : AmfSent a) : Option (List String) := ((x.follows.bind (·.response)).bind fun r => (headerIn r.headers "location").bind Http.Uri.read).map (·.path)

/-- A request to replace or to end a subscription has in its URI the identity of this subscription: the path is the one that the Location header gave when the subscription was created. -/
abbrev commSubscriptionIsAddressedByItsUri : Rule (AmfSent "comm subscription is addressed by its uri") where
  sources := [⟨"29.518", "6.1.3.4.2"⟩, ⟨"29.518", "6.1.3.7.2"⟩, ⟨"29.518", "6.1.3.10.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.unsubscribeMessages, .replaceStatus, .unsubscribeStatus, .unsubscribeNonUe] && x.byNf && (placeBefore x).isSome
  demands x := (placeBefore x).any fun p => afterSegment commService.api p == afterSegment commService.api x.request.path
  respected := { sent := commAsk .unsubscribeStatus, follows := some (commTurn .subscribeStatus "{}" 201 "{}" [("location", "https://amf1.example.com/namf-comm/v1/subscriptions/s7")]) }
  broken := { sent := commAsk .unsubscribeStatus, follows := some (commTurn .subscribeStatus "{}" 201 "{}" [("location", "https://amf1.example.com/namf-comm/v1/subscriptions/s8")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commSubscriptionIsAddressedByItsUri.watch : Watch commSubscriptionIsAddressedByItsUri where read := amfMessages "comm subscription is addressed by its uri"

/-- A consumer sends no request to the URI that the Location header of an answer 202 to its transfer gave. -/
abbrev storedMessageIsNotAddressed : Rule (AmfSent "stored message is not addressed") where
  sources := [⟨"29.518", "6.1.3.5.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && opBefore x == some .transferMessage && ((x.follows.bind (·.response)).any (·.status == 202)) && (placeBefore x).isSome && !(x.op.any (·.isNotification))
  demands x := (placeBefore x == some x.request.path) == false
  respected := { sent := commAsk .transferMessage "{}", follows := some (commTurn .transferMessage "{}" 202 "{}" [("location", "https://amf1.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001/n1-n2-messages/m1")]) }
  broken := { sent := { commAsk .transferMessage with request := { (commAsk .transferMessage).request with method := "GET", path := ["namf-comm", "v1", "ue-contexts", "imsi-123450000000001", "n1-n2-messages", "m1"] } }, follows := some (commTurn .transferMessage "{}" 202 "{}" [("location", "https://amf1.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001/n1-n2-messages/m1")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedMessageIsNotAddressed.watch : Watch storedMessageIsNotAddressed where read := amfMessages "stored message is not addressed"

/-- A consumer uses the URI of a stored N1 or N2 message only to match the notification of a failure with its transfer. -/
abbrev storedMessageUriOnlyMatchesFailures : Rule (AmfDeed "stored message uri only matches failures") where
  sources := [⟨"29.518", "6.1.3.5.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.deed == "uses the URI of a stored message for something else than to match a failure with its transfer"
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "uses the URI of a stored message for something else than to match a failure with its transfer", done := false }
  broken := { nfType := "SMF", deed := "uses the URI of a stored message for something else than to match a failure with its transfer", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedMessageUriOnlyMatchesFailures.watch : Watch storedMessageUriOnlyMatchesFailures where read := amfDeeds "stored message uri only matches failures"

/-- The resources of the service with their archetype of 29.501: a document (C.1) or a collection (C.2). -/
def commArchetypes : List (String × String) := [("Individual ueContext", "document"), ("N1N2 Subscriptions Collection for Individual UE Contexts", "collection"), ("N1N2 Individual Subscription", "document"), ("N1N2 Messages Collection", "collection"), ("subscriptions collection", "collection"),
  ("individual subscription", "document"), ("Non UE N2 Messages Collection", "collection"), ("Non UE N2 Messages Subscriptions Collection", "collection"), ("Non UE N2 Message Notification Individual Subscription", "document")]

/-- Each resource of the service is built as its archetype of 29.501 says (`commArchetypes`): as a document, 29.501 C.1, for the context of a UE and for each single subscription; as a collection, 29.501 C.2, for the N1 and N2 messages, the N2 messages of no UE, and the three sets of subscriptions. `about`: the resource; `known`: the archetype that the AMF gives it. -/
abbrev commResourcesFollowTheirArchetype : Rule (AmfDeed "comm resources follow their archetype") where
  sources := [⟨"29.518", "6.1.3.2.1"⟩, ⟨"29.518", "6.1.3.3.1"⟩, ⟨"29.518", "6.1.3.4.1"⟩, ⟨"29.518", "6.1.3.5.1"⟩, ⟨"29.518", "6.1.3.6.1"⟩, ⟨"29.518", "6.1.3.7.1"⟩, ⟨"29.518", "6.1.3.8.1"⟩, ⟨"29.518", "6.1.3.9.1"⟩,
    ⟨"29.518", "6.1.3.10.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.deed == "builds a resource by an archetype of 29.501" && x.done && commArchetypes.any (·.1 == x.about) && !(x.knows "archetype").isEmpty
  demands x := (x.knows "archetype").all fun t => commArchetypes.contains (x.about, t)
  respected := { nfType := "AMF", deed := "builds a resource by an archetype of 29.501", about := "Individual ueContext", known := [("archetype", "document")], done := true }
  broken := { nfType := "AMF", deed := "builds a resource by an archetype of 29.501", about := "Individual ueContext", known := [("archetype", "collection")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commResourcesFollowTheirArchetype.watch : Watch commResourcesFollowTheirArchetype where read := amfDeeds "comm resources follow their archetype"

/-! ## The identity of the UE in the URI -/

/-- What sort of identity a `ueContextId` is, by its beginning; none when the beginning tells nothing. -/
def identityKind (s : String) : Option String := (([("5g-guti-", "5G-GUTI"), ("cid-", "LCS correlation identity"), ("imsi-", "SUPI"), ("nai-", "SUPI"), ("gci-", "SUPI"), ("gli-", "SUPI"), ("imei-", "PEI"), ("imeisv-", "PEI"), ("mac-", "PEI"), ("eui-", "PEI")] : List (String × String)).find? fun (b, _) => Nrf.startsWithText s b).map (·.2)
/-- The identity of the UE in the path of a request to this service. -/
def ueContextIdIn (path : List String) : Option String := match afterSegment commService.api path with | some (_ :: "ue-contexts" :: i :: _) => some i | _ => none
/-- The sort of this identity. -/
def ueKindOf {a : String} (x : AmfSent a) : Option String := (ueContextIdIn x.request.path).bind identityKind
/-- The sorts of identities with which each operation names the UE.
From: 29.518 6.1.3.2.3.1, 29.518 6.1.3.2.4, 29.518 6.1.3.3.2, 29.518 6.1.3.4.2, 29.518 6.1.3.5.2 -/
def identitiesFor : CommOp → List String
  | .transferContext => ["5G-GUTI", "SUPI"] | .updateRegistration => ["5G-GUTI"] | .transferMessage => ["SUPI", "PEI", "LCS correlation identity"] | _ => ["SUPI", "PEI"]
def digitsBetween (low high : Nat) (l : List Char) : Bool := low ≤ l.length && l.length ≤ high && l.all Char.isDigit
/-- A 5G-GUTI is `5g-guti-`, the 5 or 6 digits of the network and 14 hexadecimal digits. An identity of the location services is `cid-` and up to 255 characters. In the URI of a transfer of messages, a PEI is `imei-` and 15 digits, or `imeisv-` and 16. -/
def ueIdentityHasItsForm (o : CommOp) (s : String) : Bool := match identityKind s with
  | some "5G-GUTI" => let r := s.toList.drop 8; let isHex := fun (c : Char) => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F'); (r.length == 19 || r.length == 20) && (r.take (r.length - 14)).all Char.isDigit && (r.drop (r.length - 14)).all isHex
  | some "LCS correlation identity" => let n := (s.toList.drop 4).length; 1 ≤ n && n ≤ 255
  | some "PEI" => o != .transferMessage || if Nrf.startsWithText s "imei-" then digitsBetween 15 15 (s.toList.drop 5) else Nrf.startsWithText s "imeisv-" && digitsBetween 16 16 (s.toList.drop 7)
  | _ => true
/-- The two cases in which a UE registered for emergency has no SUPI to count on. -/
def emergencyWithoutUicc : String := "the UE is registered for emergency, and it has no UICC"

/-- The `ueContextId` in the URI is an identity of the sort that the operation takes (`identitiesFor`): a 5G-GUTI or a SUPI to transfer the context of a UE; a 5G-GUTI to tell the status of the registration; a SUPI or a PEI to create, release or relocate a context, to cancel the relocation, to assign EPS bearer identities and for subscriptions; and for the transfer of N1 and N2 messages a SUPI, a PEI or an LCS correlation identity. It has the form of its sort (`ueIdentityHasItsForm`). -/
abbrev ueIsNamedByTheRightIdentity : Rule (AmfSent "ue is named by the right identity") where
  sources := [⟨"29.518", "6.1.3.2.2"⟩, ⟨"29.518", "6.1.3.3.2"⟩, ⟨"29.518", "6.1.3.4.2"⟩, ⟨"29.518", "6.1.3.5.2"⟩, ⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.1"⟩, ⟨"29.518", "6.1.3.2.4.3.1"⟩, ⟨"29.518", "6.1.3.2.4.4.1"⟩,
    ⟨"29.518", "6.1.3.2.4.5.1"⟩, ⟨"29.518", "6.1.3.2.4.6.1"⟩, ⟨"29.518", "6.1.3.2.4.7.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && x.op.isSome && (ueKindOf x).isSome
  demands x := x.op.any fun o => (ueKindOf x).any (identitiesFor o).contains && (ueContextIdIn x.request.path).any (ueIdentityHasItsForm o)
  respected := { sent := commAsk .updateRegistration "{}" }
  broken := { sent := commAsk .updateRegistration "{}" (ids := ["imsi-123450000000001"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIsNamedByTheRightIdentity.watch : Watch ueIsNamedByTheRightIdentity where read := amfMessages "ue is named by the right identity"

/-- A URI that names the UE by its SUPI or its PEI takes the PEI when the UE is registered for emergency and has no UICC, or its SUPI is not authenticated. -/
abbrev emergencyUeIsNamedByItsPei : Rule (AmfSent "emergency ue is named by its pei") where
  sources := [⟨"29.518", "6.1.3.2.2"⟩, ⟨"29.518", "6.1.3.3.2"⟩, ⟨"29.518", "6.1.3.4.2"⟩, ⟨"29.518", "6.1.3.5.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && x.op.any (fun o => (identitiesFor o).contains "PEI") && ["SUPI", "PEI"].any (ueKindOf x == some ·) && (x.is emergencyUnauthenticated || x.is emergencyWithoutUicc)
  demands x := ueKindOf x == some "PEI"
  respected := { sent := commAsk .releaseContext "{\"ngapCause\":{\"group\":0,\"value\":1}}" (ids := ["imei-012345678901234"]), told := [(emergencyUnauthenticated, true)] }
  broken := { sent := commAsk .releaseContext "{\"ngapCause\":{\"group\":0,\"value\":1}}", told := [(emergencyUnauthenticated, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyUeIsNamedByItsPei.watch : Watch emergencyUeIsNamedByItsPei where read := amfMessages "emergency ue is named by its pei"

/-- In every other case, a URI that names the UE by its SUPI or its PEI takes the SUPI. -/
abbrev otherUesAreNamedByTheirSupi : Rule (AmfSent "other ues are named by their supi") where
  sources := [⟨"29.518", "6.1.3.2.2"⟩, ⟨"29.518", "6.1.3.3.2"⟩, ⟨"29.518", "6.1.3.4.2"⟩, ⟨"29.518", "6.1.3.5.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && x.op.any (fun o => (identitiesFor o).contains "PEI") && ["SUPI", "PEI"].any (ueKindOf x == some ·) && x.isNot emergencyUnauthenticated && x.isNot emergencyWithoutUicc
  demands x := ueKindOf x == some "SUPI"
  respected := { sent := commAsk .releaseContext "{\"ngapCause\":{\"group\":0,\"value\":1}}", told := [(emergencyUnauthenticated, false), (emergencyWithoutUicc, false)] }
  broken := { sent := commAsk .releaseContext "{\"ngapCause\":{\"group\":0,\"value\":1}}" (ids := ["imei-012345678901234"]), told := [(emergencyUnauthenticated, false), (emergencyWithoutUicc, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherUesAreNamedByTheirSupi.watch : Watch otherUesAreNamedByTheirSupi where read := amfMessages "other ues are named by their supi"

/-- What allows an LCS correlation identity in the URI. -/
def relatedToLcs : String := "the N1 and N2 messages are related to the location services"
def correlationGiven : String := "the AMF gave the LMF this LCS correlation identity in an earlier location request"

/-- An LMF may name the UE by an LCS correlation identity to transfer N1 and N2 messages of the location services, when the AMF gave it this identity in an earlier location request. -/
abbrev correlationIdentityMayNameTheUe : Rule (AmfSent "correlation identity may name the ue") where
  sources := [⟨"29.518", "6.1.3.5.2"⟩]
  strength := .may
  actors := ["LMF"]
  applies x := x.asksFor [.transferMessage] && x.byNf && x.is relatedToLcs && x.is correlationGiven
  demands x := ueKindOf x == some "LCS correlation identity"
  respected := { sent := commAsk .transferMessage "{}" (ids := ["cid-4711"]), told := [(relatedToLcs, true), (correlationGiven, true)] }
  broken := { sent := commAsk .transferMessage "{}", told := [(relatedToLcs, true), (correlationGiven, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationIdentityMayNameTheUe.watch : Watch correlationIdentityMayNameTheUe where read := amfMessages "correlation identity may name the ue"

/-- An LCS correlation identity names the UE only in the transfer of N1 and N2 messages that are related to the location services. -/
abbrev correlationIdentityIsForLcsOnly : Rule (AmfSent "correlation identity is for lcs only") where
  sources := [⟨"29.518", "6.1.3.5.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.transferMessage] && x.byNf && x.isNot relatedToLcs
  demands x := (ueKindOf x == some "LCS correlation identity") == false
  respected := { sent := commAsk .transferMessage "{}", told := [(relatedToLcs, false)] }
  broken := { sent := commAsk .transferMessage "{}" (ids := ["cid-4711"]), told := [(relatedToLcs, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationIdentityIsForLcsOnly.watch : Watch correlationIdentityIsForLcsOnly where read := amfMessages "correlation identity is for lcs only"

/-! ## Bodies -/

/-- The body is of a data type that the table of its operation has for it (`commBodies`). -/
def hasCommBody {a : String} (x : AmfSent a) : Bool := x.op.any fun o => (commService.formsOf o.name x.status).any fun f => commBook.fitsIn 24 f x.json
/-- The table of the operation has a body for the request, or for this success. -/
def takesBody {a : String} (x : AmfSent a) : Bool := x.status < 300 && x.op.any fun o => !(commService.formsOf o.name x.status).isEmpty

/-- A request or a success of the service has the body that the table of its operation asks for (`commBodies`), alone or as the JSON part of a multipart message. All of them are mandatory but those of a subscription to the N1 and N2 messages of a UE, in the request and in the answer. -/
abbrev commMessagesHaveTheirBody : Rule (AmfSent "comm messages have their body") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩,
    ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.byNf && takesBody x && !x.opIn [.subscribeMessages]
  demands x := hasCommBody x
  respected := { sent := commAsk .releaseContext "{\"ngapCause\":{\"group\":0,\"value\":1}}" }
  broken := { sent := commAsk .releaseContext }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commMessagesHaveTheirBody.watch : Watch commMessagesHaveTheirBody where read := amfMessages "comm messages have their body"

/-- The body of a subscription to the N1 and N2 messages of a UE, if there is one, is UeN1N2InfoSubscriptionCreateData, and that of the answer 201 UeN1N2InfoSubscriptionCreatedData. -/
abbrev messageSubscriptionHasItsBody : Rule (AmfSent "message subscription has its body") where
  sources := [⟨"29.518", "6.1.3.3.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.byNf && takesBody x && x.opIn [.subscribeMessages] && !x.sent.body.isEmpty
  demands x := hasCommBody x
  respected := { sent := commAnswer .subscribeMessages 201 "{\"n1n2NotifySubscriptionId\":\"s7\"}" (headers := [("location", "https://amf1.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001/n1-n2-messages/subscriptions/s7")]) }
  broken := { sent := commAnswer .subscribeMessages 201 "[]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageSubscriptionHasItsBody.watch : Watch messageSubscriptionHasItsBody where read := amfMessages "message subscription has its body"

/-- The body of a request to subscribe to the N1 and N2 messages of a UE says which N1 messages or which N2 information are to be notified, or both, with a callback URI for each of the two that it names. -/
abbrev messageSubscriptionSaysWhatItWants : Rule (AmfSent "message subscription says what it wants") where
  sources := [⟨"29.518", "6.1.3.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribeMessages] && x.byNf && !x.sent.body.isEmpty
  demands x := let j := x.json; (j.has "n1MessageClass" || j.has "n2InformationClass") && (!j.has "n1MessageClass" || j.has "n1NotifyCallbackUri") && (!j.has "n2InformationClass" || j.has "n2NotifyCallbackUri")
  respected := { sent := commAsk .subscribeMessages "{\"n1MessageClass\":\"LPP\",\"n1NotifyCallbackUri\":\"https://lmf1.example.com/n1\"}" }
  broken := { sent := commAsk .subscribeMessages "{\"n1MessageClass\":\"LPP\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageSubscriptionSaysWhatItWants.watch : Watch messageSubscriptionSaysWhatItWants where read := amfMessages "message subscription says what it wants"

/-- A request to transfer messages has the N1 message when one is to go to the UE, the N2 information when it is to go to the access network, and both when both are. -/
abbrev transferHasItsMessages : Rule (AmfSent "transfer has its messages") where
  sources := [⟨"29.518", "6.1.3.5.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.transferMessage] && x.byNf && (x.is "an N1 message has to go to the UE" || x.is "N2 information has to go to the access network")
  demands x := (!x.is "an N1 message has to go to the UE" || x.json.has "n1MessageContainer") && (!x.is "N2 information has to go to the access network" || x.json.has "n2InfoContainer")
  respected := { sent := commAsk .transferMessage "{\"n1MessageContainer\":{\"n1MessageClass\":\"UPDP\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}", told := [("an N1 message has to go to the UE", true)] }
  broken := { sent := commAsk .transferMessage "{\"n1MessageContainer\":{}}", told := [("an N1 message has to go to the UE", true), ("N2 information has to go to the access network", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferHasItsMessages.watch : Watch transferHasItsMessages where read := amfMessages "transfer has its messages"

/-- There is no body in a request to end a subscription, nor in an answer 204. -/
abbrev someCommMessagesHaveNoBody : Rule (AmfSent "some comm messages have no body") where
  sources := [⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩,
    ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.byNf && x.op.isSome && (x.asksFor [.unsubscribeMessages, .unsubscribeStatus, .unsubscribeNonUe] || x.status == 204)
  demands x := x.sent.body.isEmpty
  respected := { sent := commAnswer .releaseContext 204 }
  broken := { sent := commAnswer .unsubscribeStatus 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someCommMessagesHaveNoBody.watch : Watch someCommMessagesHaveNoBody where read := amfMessages "some comm messages have no body"

/-! ## Success -/

/-- The status codes of a success. -/
def CommOp.successCodes : CommOp → List Nat
  | .createContext | .relocateContext | .subscribeMessages | .subscribeStatus | .subscribeNonUe => [201] | .assignEbi | .transferContext | .updateRegistration | .transferNonUe => [200]
  | .transferMessage => [200, 202] | .replaceStatus | .notifyN2 => [200, 204] | .releaseContext | .cancelRelocation | .unsubscribeMessages | .unsubscribeStatus | .unsubscribeNonUe | .notifyStatus | .notifyNonUe | .notifyN1 | .notifyFailure => [204]

/-- A request that succeeds is answered with the code of its operation (`successCodes`): 201 when a context or a subscription is created and when a context is relocated; 204 when a context is released, a relocation cancelled or a subscription ended; 200 for an assignment of EPS bearer identities, the transfer of a context, the status of a registration and N2 information of no UE; 200 or 202 for the messages of a UE; 200 or 204 when a subscription is replaced; 204 for a notification, or 200 for one of N2 information about a UE. -/
abbrev commSuccessHasItsCode : Rule (AmfSent "comm success has its code") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && (x.succeeds || x.is "the request is fulfilled")
  demands x := x.op.any fun o => o.successCodes.contains x.status
  respected := { sent := commAnswer .releaseContext 204 }
  broken := { sent := commAnswer .subscribeStatus 200 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commSuccessHasItsCode.watch : Watch commSuccessHasItsCode where read := amfMessages "comm success has its code"

/-- A consumer that accepts a notification of N2 information about a UE answers 200 when it has information to return, and 204 otherwise. -/
abbrev answerToN2InformationHasABodyWhenNeeded : Rule (AmfSent "answer to n2 information has a body when needed") where
  sources := [⟨"29.518", "6.1.5.5.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.answersTo [.notifyN2] && x.byNf && x.succeeds && (x.is "there is information to return" || x.isNot "there is information to return")
  demands x := x.status == if x.is "there is information to return" then 200 else 204
  respected := { sent := commAnswer .notifyN2 200 "{}" (asked := "{\"n2NotifySubscriptionId\":\"s7\"}"), told := [("there is information to return", true)] }
  broken := { sent := commAnswer .notifyN2 204 (asked := "{\"n2NotifySubscriptionId\":\"s7\"}"), told := [("there is information to return", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerToN2InformationHasABodyWhenNeeded.watch : Watch answerToN2InformationHasABodyWhenNeeded where read := amfMessages "answer to n2 information has a body when needed"

/-- The paths of what an operation creates.
From: 29.518 6.1.3.2.3.1, 29.518 6.1.3.3.3.1, 29.518 6.1.3.6.3.1, 29.518 6.1.3.9.3.1 -/
def createdPaths : List (CommOp × List String) := [(.createContext, ["ue-contexts", "*"]), (.subscribeMessages, ["ue-contexts", "*", "n1-n2-messages", "subscriptions", "*"]), (.subscribeStatus, ["subscriptions", "*"]), (.subscribeNonUe, ["non-ue-n2-messages", "subscriptions", "*"])]
def isCreatedPath (o : CommOp) (p : List String) : Bool := match afterSegment commService.api p with | some ("v1" :: r) => createdPaths.any (fun (k, w) => k == o && fitsPath w r) && r.getLast? != some "" | _ => false

/-- The answer 201 to the creation of the context of a UE or of a subscription has a Location header with the URI of the new resource (`createdPaths`). -/
abbrev createdCommResourceIsAtItsUri : Rule (AmfSent "created comm resource is at its uri") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.answersTo [.createContext, .subscribeMessages, .subscribeStatus, .subscribeNonUe] && x.byAmf && x.status == 201
  demands x := ((x.header "location").bind Http.Uri.read).any fun u => x.op.any (isCreatedPath · u.path)
  respected := { sent := commAnswer .subscribeStatus 201 "{\"amfStatusUri\":\"https://smf1.example.com/n\"}" (headers := [("location", "https://amf1.example.com/namf-comm/v1/subscriptions/s7")]) }
  broken := { sent := commAnswer .subscribeStatus 201 "{}" (headers := [("location", "https://amf1.example.com/namf-comm/v1/subscriptions")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdCommResourceIsAtItsUri.watch : Watch createdCommResourceIsAtItsUri where read := amfMessages "created comm resource is at its uri"

/-- The answer 202 to a transfer of messages has a Location header with the URI of the resource that holds the status of the transfer at the AMF. -/
abbrev storedMessageHasAUri : Rule (AmfSent "stored message has a uri") where
  sources := [⟨"29.518", "6.1.3.5.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.answersTo [.transferMessage] && x.byAmf && x.status == 202
  demands x := ((x.header "location").bind Http.Uri.read).isSome
  respected := { sent := commAnswer .transferMessage 202 "{\"cause\":\"ATTEMPTING_TO_REACH_UE\"}" (headers := [("location", "https://amf1.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001/n1-n2-messages/m1")]) }
  broken := { sent := commAnswer .transferMessage 202 "{\"cause\":\"ATTEMPTING_TO_REACH_UE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedMessageHasAUri.watch : Watch storedMessageHasAUri where read := amfMessages "stored message has a uri"

/-- When the context of the UE is created in another target AMF than the initial one that answers, the answer 201 has the header 3gpp-Sbi-Producer-Id. -/
abbrev otherTargetAmfIsNamed : Rule (AmfSent "other target amf is named") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.answersTo [.createContext] && x.byAmf && x.status == 201 && x.is "the UE context was created in another AMF than the one that answers"
  demands x := (x.header "3gpp-sbi-producer-id").isSome
  respected := { sent := commAnswer .createContext 201 "{\"ueContext\":{},\"targetToSourceData\":{\"ngapIeType\":\"TAR_TO_SRC_CONTAINER\",\"ngapData\":{\"contentId\":\"n2\"}},\"pduSessionList\":[{\"pduSessionId\":5}]}" (headers := [("location", "https://amf2.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001"), ("3gpp-sbi-producer-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]), told := [("the UE context was created in another AMF than the one that answers", true)] }
  broken := { sent := commAnswer .createContext 201 "{\"ueContext\":{},\"targetToSourceData\":{\"ngapIeType\":\"TAR_TO_SRC_CONTAINER\",\"ngapData\":{\"contentId\":\"n2\"}},\"pduSessionList\":[{\"pduSessionId\":5}]}" (headers := [("location", "https://amf2.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001")]), told := [("the UE context was created in another AMF than the one that answers", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTargetAmfIsNamed.watch : Watch otherTargetAmfIsNamed where read := amfMessages "other target amf is named"

/-- The header 3gpp-Sbi-Producer-Id of the answer 201 to the creation of the context of a UE gives the AMF that serves this context. -/
abbrev namedTargetAmfServesTheContext : Rule (AmfSent "named target amf serves the context") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.answersTo [.createContext] && x.byAmf && x.status == 201 && (x.header "3gpp-sbi-producer-id").isSome && !(x.known "AMF that serves the created UE context").isEmpty
  demands x := (x.known "AMF that serves the created UE context").any fun i => x.header "3gpp-sbi-producer-id" == some i
  respected := { sent := commAnswer .createContext 201 "{\"ueContext\":{},\"targetToSourceData\":{\"ngapIeType\":\"TAR_TO_SRC_CONTAINER\",\"ngapData\":{\"contentId\":\"n2\"}},\"pduSessionList\":[{\"pduSessionId\":5}]}" (headers := [("location", "https://amf2.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001"), ("3gpp-sbi-producer-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]) (facts := [.known "AMF that serves the created UE context" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  broken := { sent := commAnswer .createContext 201 "{\"ueContext\":{},\"targetToSourceData\":{\"ngapIeType\":\"TAR_TO_SRC_CONTAINER\",\"ngapData\":{\"contentId\":\"n2\"}},\"pduSessionList\":[{\"pduSessionId\":5}]}" (headers := [("location", "https://amf2.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001"), ("3gpp-sbi-producer-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a08")]) (facts := [.known "AMF that serves the created UE context" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namedTargetAmfServesTheContext.watch : Watch namedTargetAmfServesTheContext where read := amfMessages "named target amf serves the context"

/-- What becomes of a transfer of messages that the AMF accepts, with the status code and the cause of the answer.
From: 29.518 6.1.3.5.3.1 -/
def transferOutcomes : List (String × Nat × String) := [
  ("the AMF stored the message for an asynchronous transfer", 202, "WAITING_FOR_ASYNCHRONOUS_TRANSFER"), ("the AMF stored the message and pages the UE", 202, "ATTEMPTING_TO_REACH_UE"), ("the AMF transfers the message to the UE or to the access network", 200, "N1_N2_TRANSFER_INITIATED"),
  ("the UE is idle, the request said to skip the N1 message then, and the AMF discards it", 200, "N1_MSG_NOT_TRANSFERRED"), ("the UE is connected outside the area of validity of the request, and the AMF discards the message", 200, "N2_MSG_NOT_TRANSFERRED")]
def outcomesOf {a : String} (x : AmfSent a) : List (String × Nat × String) := transferOutcomes.filter fun (c, _) => x.is c

/-- The answer to an accepted transfer of messages tells what becomes of them (`transferOutcomes`): 202 when the AMF stores them, for an asynchronous transfer or while it pages the UE; 200 when it transfers them, when it discards an N1 message for an idle UE because the request said so, or when it discards the N2 information, with the N1 message if there is one, because the connected UE is outside the area of validity; each with its cause. -/
abbrev transferAnswerTellsItsOutcome : Rule (AmfSent "transfer answer tells its outcome") where
  sources := [⟨"29.518", "6.1.3.5.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.grants [.transferMessage] && x.byAmf && !(outcomesOf x).isEmpty
  demands x := (outcomesOf x).any fun (_, s, c) => x.status == s && textAt x.json "cause" == some c
  respected := { sent := commAnswer .transferMessage 200 "{\"cause\":\"N1_N2_TRANSFER_INITIATED\"}", told := [("the AMF transfers the message to the UE or to the access network", true)] }
  broken := { sent := commAnswer .transferMessage 200 "{\"cause\":\"N1_N2_TRANSFER_INITIATED\"}", told := [("the AMF stored the message and pages the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferAnswerTellsItsOutcome.watch : Watch transferAnswerTellsItsOutcome where read := amfMessages "transfer answer tells its outcome"

/-- The cause in the answer to an accepted transfer of messages is one of those of its status code (`transferOutcomes`). -/
abbrev transferCauseFitsItsCode : Rule (AmfSent "transfer cause fits its code") where
  sources := [⟨"29.518", "6.1.3.5.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.grants [.transferMessage] && x.byAmf
  demands x := transferOutcomes.any fun (_, s, c) => x.status == s && textAt x.json "cause" == some c
  respected := { sent := commAnswer .transferMessage 200 "{\"cause\":\"N1_MSG_NOT_TRANSFERRED\"}" }
  broken := { sent := commAnswer .transferMessage 200 "{\"cause\":\"ATTEMPTING_TO_REACH_UE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferCauseFitsItsCode.watch : Watch transferCauseFitsItsCode where read := amfMessages "transfer cause fits its code"

/-! ## Redirections -/

/-- An NF sends its client elsewhere. -/
def commSentElsewhere {a : String} (x : AmfSent a) : Bool := !x.isRequest && x.byNf && x.op.isSome && (x.status == 307 || x.status == 308)
/-- The Location header gives another URI than the one of the request; for a request to the AMF, one of the same resource. -/
def commLeadsElsewhere {a : String} (x : AmfSent a) : Bool := (x.header "location").any fun l => (Http.Uri.read l).any fun u =>
  !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && x.op.any fun o => o.isNotification || (commService.hasPath o.row u.path && (afterSegment commService.api u.path) == afterSegment commService.api x.request.path)
def anotherInstance : String := "another instance has to take the request"

/-- A request of any operation may be answered with 307 or 308, which sends it to another instance: of the service within the AMF, of the AMF set or of its service set, or to another endpoint of the consumer for a notification. -/
abbrev commRequestsMayBeRedirected : Rule (AmfSent "comm requests may be redirected") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩, ⟨"29.518", "6.1.10"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && x.is anotherInstance
  demands x := x.status == 307 || x.status == 308
  respected := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7")]), told := [(anotherInstance, true)] }
  broken := { sent := commAnswer .unsubscribeStatus 500, told := [(anotherInstance, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commRequestsMayBeRedirected.watch : Watch commRequestsMayBeRedirected where read := amfMessages "comm requests may be redirected"

/-- An answer 307 or 308 of an NF has a Location header. To a request to the AMF, it gives another URI of the same resource, at another instance of the service within the same AMF, AMF set or service set; to a notification, the endpoint of the consumer to which it is to go. Only when an SCP or a SEPP leads to the same target over another one does 29.500 6.10.9.1 apply instead. -/
abbrev commRedirectionGivesAnotherUri : Rule (AmfSent "comm redirection gives another uri") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := commSentElsewhere x
  demands x := commLeadsElsewhere x
  respected := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7")]) }
  broken := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf1.example.com/namf-comm/v1/subscriptions/s7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commRedirectionGivesAnotherUri.watch : Watch commRedirectionGivesAnotherUri where read := amfMessages "comm redirection gives another uri"

/-- The instance to which an AMF sends a request with 307 or 308 is in the same AMF, or in the same AMF set or AMF service set. -/
abbrev redirectionStaysInTheSet : Rule (AmfSent "redirection stays in the set") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.10"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := commSentElsewhere x && x.byAmf && ["the new target is in the same AMF", "the new target is in the same AMF set or service set"].any x.isNot && ["the new target is in the same AMF", "the new target is in the same AMF set or service set"].all (fun c => x.is c || x.isNot c)
  demands x := ["the new target is in the same AMF", "the new target is in the same AMF set or service set"].any x.is
  respected := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7")]), told := [("the new target is in the same AMF", false), ("the new target is in the same AMF set or service set", true)] }
  broken := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7")]), told := [("the new target is in the same AMF", false), ("the new target is in the same AMF set or service set", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionStaysInTheSet.watch : Watch redirectionStaysInTheSet where read := amfMessages "redirection stays in the set"

/-- An answer 307 or 308 may have the header 3gpp-Sbi-Target-Nf-Id. -/
abbrev newCommTargetMayBeNamed : Rule (AmfSent "new comm target may be named") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := commSentElsewhere x
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]) }
  broken := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newCommTargetMayBeNamed.watch : Watch newCommTargetMayBeNamed where read := amfMessages "new comm target may be named"

/-- The header 3gpp-Sbi-Target-Nf-Id of an answer 307 or 308 gives the identity of the NF instance, or of the service instance, to which the request is sent. -/
abbrev newCommTargetIsTrue : Rule (AmfSent "new comm target is true") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := commSentElsewhere x && (x.header "3gpp-sbi-target-nf-id").isSome && !(x.known "identity of the new target").isEmpty
  demands x := (x.known "identity of the new target").any fun i => x.header "3gpp-sbi-target-nf-id" == some i
  respected := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  broken := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a08")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newCommTargetIsTrue.watch : Watch newCommTargetIsTrue where read := amfMessages "new comm target is true"

/-- An AMF of a set that sends a request with 307 or 308 to a different AMF of the set names this AMF in the header 3gpp-Sbi-Target-Nf-Id. -/
abbrev otherAmfOfTheSetIsNamed : Rule (AmfSent "other amf of the set is named") where
  sources := [⟨"29.518", "6.1.10"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := commSentElsewhere x && x.byAmf && x.is "the new target is a different AMF of the AMF set"
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]), told := [("the new target is a different AMF of the AMF set", true)] }
  broken := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7")]), told := [("the new target is a different AMF of the AMF set", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAmfOfTheSetIsNamed.watch : Watch otherAmfOfTheSetIsNamed where read := amfMessages "other amf of the set is named"

/-- For these operations the text lets only an SCP insert the RedirectResponse, and not a SEPP. -/
def onlyScpInserts : List CommOp := [.assignEbi, .relocateContext, .cancelRelocation]

/-- An answer 307 or 308 may have a RedirectResponse as its body. An SCP may be the one that inserts it, and a SEPP too, but for the operations of `onlyScpInserts`. -/
abbrev commRedirectionMayHaveABody : Rule (AmfSent "comm redirection may have a body") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer", "SCP", "SEPP"]
  applies x := !x.isRequest && x.op.isSome && (x.status == 307 || x.status == 308) && (x.byNf || x.sent.sender.kind == .scp || x.sent.sender.kind == .sepp && !x.opIn onlyScpInserts)
  demands x := !x.sent.body.isEmpty && commBook.fitsType "RedirectResponse" x.json
  respected := { sent := commAnswer .unsubscribeStatus 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7"), ("content-type", "application/json")]) }
  broken := { sent := commAnswer .unsubscribeStatus 307 (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commRedirectionMayHaveABody.watch : Watch commRedirectionMayHaveABody where read := amfMessages "comm redirection may have a body"

/-- The body of an answer 307 or 308 of an NF, if there is one, is a RedirectResponse. -/
abbrev bodyOfACommRedirectionHasItsType : Rule (AmfSent "body of a comm redirection has its type") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := commSentElsewhere x && !x.sent.body.isEmpty
  demands x := commBook.fitsType "RedirectResponse" x.json
  respected := { sent := commAnswer .unsubscribeStatus 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7")]) }
  broken := { sent := commAnswer .unsubscribeStatus 307 "{\"cause\":5}" (headers := [("location", "https://amf2.example.com/namf-comm/v1/subscriptions/s7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodyOfACommRedirectionHasItsType.watch : Watch bodyOfACommRedirectionHasItsType where read := amfMessages "body of a comm redirection has its type"

/-- When an AMF answers 307 to a transfer of messages because the context of the UE is not fully available during a planned maintenance, such as that of an AMF without UDSF, the cause in the body is NF_CONSUMER_REDIRECT_ONE_TXN. -/
abbrev plannedMaintenanceRedirectsOnce : Rule (AmfSent "planned maintenance redirects once") where
  sources := [⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.7.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.answersTo [.transferMessage] && x.byAmf && x.status == 307 && x.is "the UE context is not fully available at the target during a planned maintenance"
  demands x := textAt x.json "cause" == some "NF_CONSUMER_REDIRECT_ONE_TXN"
  respected := { sent := commAnswer .transferMessage 307 "{\"cause\":\"NF_CONSUMER_REDIRECT_ONE_TXN\"}" (headers := [("location", "https://amf2.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001/n1-n2-messages")]), told := [("the UE context is not fully available at the target during a planned maintenance", true)] }
  broken := { sent := commAnswer .transferMessage 307, told := [("the UE context is not fully available at the target during a planned maintenance", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plannedMaintenanceRedirectsOnce.watch : Watch plannedMaintenanceRedirectsOnce where read := amfMessages "planned maintenance redirects once"

/-- An SCP that chooses another AMF instance for a request gives the identity of this instance in the header 3gpp-Sbi-Producer-Id, as 29.500 6.10.3.4 says. -/
abbrev scpNamesTheReselectedAmf : Rule (AmfDeed "scp names the reselected amf") where
  sources := [⟨"29.518", "6.1.10"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind == .scp && x.deed == "gives the identity of the AMF instance that it reselected in 3gpp-Sbi-Producer-Id"
  demands x := x.done
  respected := { kind := .scp, deed := "gives the identity of the AMF instance that it reselected in 3gpp-Sbi-Producer-Id", done := true }
  broken := { kind := .scp, deed := "gives the identity of the AMF instance that it reselected in 3gpp-Sbi-Producer-Id", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpNamesTheReselectedAmf.watch : Watch scpNamesTheReselectedAmf where read := amfDeeds "scp names the reselected amf"

end FiveG.Amf
