import FiveG.Amf.ExposureServices
import FiveG.Amf.Api

/-! What the messages of the five other services of the AMF have in common: operations with their methods and URIs, the identity of the UE in them, bodies and success (29.518 6.2 to 6.6). Each rule is over the list of services, with the names and the values of each. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment fitsPath)
open FiveG.CommonData
open FiveG.SmPolicy (gives)

/-! ## Methods and URIs -/

/-- What a node wants, and the operation for it.
From: 29.518 6.2.3.1, 29.518 6.3.3.1, 29.518 6.4.3.2.4.1, 29.518 6.5.3.1, 29.518 6.6.3.1 -/
def namfPurposes : List (String × NamfOp) := [
  ("a subscription to events of the AMF has to be created", .subscribe), ("a subscription to events of the AMF has to be modified", .modify), ("a subscription to events of the AMF has to end", .unsubscribe),
  ("a bulk subscription at the level of an AMF set has to be created", .subscribeSet), ("a bulk subscription at the level of an AMF set has to be modified", .modifySet), ("a bulk subscription at the level of an AMF set has to end", .unsubscribeSet),
  ("an event of a subscription has to be reported", .notifyEvents),
  ("a UE has to be made reachable", .enableReachability), ("the information with which the terminating domain is selected for a UE is wanted", .provideDomain), ("the UEs of an MBS session have to be brought to CM-CONNECTED", .enableGroup),
  ("the UEs of an MBS session that are reachable, or that do not answer the paging, have to be told", .notifyReachability),
  ("the position of a UE is wanted", .providePosition), ("the location of a UE that the network provides is wanted", .provideLocation), ("a periodic or triggered location of a UE has to be cancelled", .cancelLocation), ("a location event of a UE has to be told", .notifyLocation),
  ("a broadcast MBS session context has to be created", .createBroadcast), ("a broadcast MBS session context has to be updated", .updateBroadcast), ("a broadcast MBS session context has to be released", .releaseBroadcast),
  ("a change of the status of a broadcast MBS session context has to be reported", .notifyBroadcast),
  ("N2 information of a multicast MBS session has to go to the NG-RAN nodes that serve it", .transferMulticast), ("the failure of an N2 procedure of a multicast MBS session with an NG-RAN node has to be reported", .notifyMulticast)]
def namfPurposesOf {a : String} (x : AmfSent a) : List (String × NamfOp) := namfPurposes.filter fun (c, _) => x.is c

/-- A request of one of the five services is for the operation that serves what the node wants (`namfPurposes`): one operation each to create, modify and end a subscription to events, of one AMF or of an AMF set; to make a UE or the UEs of an MBS session reachable; to learn what the selection of the terminating domain needs; to ask for a position or for the location that the network provides, and to cancel a location; to create, update and release a broadcast context; to transfer N2 information of a multicast session; and for each notification. -/
abbrev namfOperationsServeTheirPurpose : Rule (AmfSent "namf operations serve their purpose") where
  sources := [⟨"29.518", "6.2.3.1"⟩, ⟨"29.518", "6.2.5.1"⟩, ⟨"29.518", "6.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.1"⟩, ⟨"29.518", "6.3.5.2"⟩,
    ⟨"29.518", "6.4.3.1"⟩, ⟨"29.518", "6.4.3.2.4.1"⟩, ⟨"29.518", "6.4.5.1"⟩, ⟨"29.518", "6.4.5.2.1"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.1"⟩, ⟨"29.518", "6.5.3.3.4.1"⟩,
    ⟨"29.518", "6.5.5.1"⟩, ⟨"29.518", "6.5.5.2.1"⟩, ⟨"29.518", "6.6.3.1"⟩, ⟨"29.518", "6.6.3.1.1"⟩, ⟨"29.518", "6.6.3.1.4.1"⟩, ⟨"29.518", "6.6.3.1.4.2.1"⟩, ⟨"29.518", "6.6.5.1"⟩,
    ⟨"29.518", "6.6.5.2.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && x.namf.isSome && !(namfPurposesOf x).isEmpty
  demands x := (namfPurposesOf x).any fun (_, o) => x.namfIn [o]
  respected := { sent := namfAsk .unsubscribe, told := [("a subscription to events of the AMF has to end", true)] }
  broken := { sent := namfAsk .unsubscribeSet, told := [("a subscription to events of the AMF has to end", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfOperationsServeTheirPurpose.watch : Watch namfOperationsServeTheirPurpose where read := amfMessages "namf operations serve their purpose"

/-- Where a consumer gave the URI of a notification: the operation of the exchange, and the way to the attribute in its request.
From: 29.518 6.2.5.2.1, 29.518 6.3.5.2.1, 29.518 6.4.5.2.2, 29.518 6.5.5.2.2, 29.518 6.6.5.2.2 -/
def namfCallbackSources : List (NamfOp × NamfOp × List String) := ([NamfOp.subscribe, .subscribeSet].flatMap fun o => ["eventNotifyUri", "subsChangeNotifyUri"].map fun k => (.notifyEvents, o, ["subscription", k])) ++ [
  (.notifyReachability, .enableGroup, ["reachabilityNotifyUri"]), (.notifyLocation, .providePosition, ["locationNotificationUri"]), (.notifyBroadcast, .createBroadcast, ["notifyUri"]), (.notifyBroadcast, .updateBroadcast, ["notifyUri"]),
  (.notifyMulticast, .transferMulticast, ["notifyUri"])]
/-- The operation of the exchange on which this message rests, and the body of its request. -/
def namfBefore {a : String} (x : AmfSent a) : Option NamfOp := x.follows.bind fun t => (namfServices.findSome? fun (s : AmfService) => s.opOf t.request []).bind NamfOp.ofName
def bodyBefore {a : String} (x : AmfSent a) : Json := ((x.follows.map fun t => Nrf.rootJson t.request.headers t.request.body)).getD .null
/-- The URIs that the consumer gave for a notification of this operation, in the exchange before. -/
def namfCallbackUris {a : String} (x : AmfSent a) (o : NamfOp) : List String := namfCallbackSources.filterMap fun (n, b, w) => if n == o && namfBefore x == some b then textUnder (bodyBefore x) w else none
def goesToUri {a : String} (x : AmfSent a) (u : String) : Bool := (Http.Uri.read u).any fun v => v.path == x.request.path && (x.header "host").all fun h => sameText h (authorityInUri u)
/-- The request has the method of its operation and the path of its resource; for a notification, it goes to a callback URI that the consumer gave, when one is known. -/
def fitsNamfOp {a : String} (x : AmfSent a) (o : NamfOp) : Bool := x.request.method == o.row.method && if o.isNotification then (namfCallbackUris x o).isEmpty || (namfCallbackUris x o).any (goesToUri x) else o.service.hasPath o.row x.request.path

/-- A request of one of the five services has the method and the URI of its operation (`namfRows`, `fitsNamfOp`): behind the name of the API and its version, the path of the resource in the table of resources, with the name of the custom operation where there is one. A notification is a POST on a URI that the consumer gave for it (`namfCallbackSources`): in its subscription to events, in the request to make the UEs of a group reachable, in the request for a position, in the request to create or to update a broadcast context, or in the transfer of N2 information. -/
abbrev namfOperationsHaveTheirMethodAndUri : Rule (AmfSent "namf operations have their method and uri") where
  sources := [⟨"29.518", "6.2.1"⟩, ⟨"29.518", "6.2.3.1"⟩, ⟨"29.518", "6.2.3.2.2"⟩, ⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.2"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩,
    ⟨"29.518", "6.2.3.4.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.2"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩, ⟨"29.518", "6.2.5.1"⟩, ⟨"29.518", "6.2.5.2.1"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.1"⟩, ⟨"29.518", "6.3.3.1"⟩, ⟨"29.518", "6.3.3.2.2"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.2"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩,
    ⟨"29.518", "6.3.3.4.2"⟩, ⟨"29.518", "6.3.3.4.4.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.1"⟩, ⟨"29.518", "6.3.5.2"⟩, ⟨"29.518", "6.3.5.2.1"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩,
    ⟨"29.518", "6.4.1"⟩, ⟨"29.518", "6.4.3.1"⟩, ⟨"29.518", "6.4.3.2.2"⟩, ⟨"29.518", "6.4.3.2.4.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩, ⟨"29.518", "6.4.3.2.4.4.2"⟩,
    ⟨"29.518", "6.4.5.1"⟩, ⟨"29.518", "6.4.5.2.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.1"⟩, ⟨"29.518", "6.5.3.1"⟩, ⟨"29.518", "6.5.3.2.2"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.2"⟩,
    ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.1"⟩, ⟨"29.518", "6.5.5.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.1"⟩,
    ⟨"29.518", "6.6.3.1"⟩, ⟨"29.518", "6.6.3.1.2"⟩, ⟨"29.518", "6.6.3.1.4.1"⟩, ⟨"29.518", "6.6.3.1.4.2.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩, ⟨"29.518", "6.6.5.1"⟩, ⟨"29.518", "6.6.5.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && (x.intent.bind NamfOp.ofName).isSome
  demands x := (x.intent.bind NamfOp.ofName).any (fitsNamfOp x)
  respected := { sent := namfAsk .notifyReachability "{}", intent := some "Namf_MT_UEReachabilityInfoNotify", follows := some (namfTurn .enableGroup "{\"ueInfoList\":[{\"ueList\":[\"imsi-123450000000001\"]}],\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}},\"reachabilityNotifyUri\":\"https://smf1.example.com/notify/7\"}" 200 "{}") }
  broken := { sent := namfAsk .notifyReachability "{}", intent := some "Namf_MT_UEReachabilityInfoNotify", follows := some (namfTurn .enableGroup "{\"ueInfoList\":[{\"ueList\":[\"imsi-123450000000001\"]}],\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}},\"reachabilityNotifyUri\":\"https://smf1.example.com/other\"}" 200 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfOperationsHaveTheirMethodAndUri.watch : Watch namfOperationsHaveTheirMethodAndUri where read := amfMessages "namf operations have their method and uri"

/-- The notification tells the identity of the subscription: one that changed, or one that was added. -/
def newSubscriptionIdentity : String := "the notification tells a change of the identity of the subscription, or a new one"
/-- The attribute with the URI for such a notification: `subsChangeNotifyUri` for the identity of the subscription when the consumer gave it, and `eventNotifyUri` in every other case. -/
def eventCallbackDue {a : String} (x : AmfSent a) : Option String := match textUnder (bodyBefore x) ["subscription", "subsChangeNotifyUri"] with
  | some u => if x.is newSubscriptionIdentity then some u else if x.isNot newSubscriptionIdentity then textUnder (bodyBefore x) ["subscription", "eventNotifyUri"] else none
  | none => textUnder (bodyBefore x) ["subscription", "eventNotifyUri"]

/-- A notification that tells a change of the identity of the subscription, or a new one, goes to the `subsChangeNotifyUri` of the subscription when the consumer gave it. Every other notification of events goes to the `eventNotifyUri`, and this one does too when there is no `subsChangeNotifyUri`. -/
abbrev eventNotificationGoesToItsUri : Rule (AmfSent "event notification goes to its uri") where
  sources := [⟨"29.518", "6.2.5.1"⟩, ⟨"29.518", "6.2.5.2"⟩, ⟨"29.518", "6.2.5.2.1"⟩, ⟨"29.518", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.wants [.notifyEvents] && x.byAmf && [some NamfOp.subscribe, some .subscribeSet].contains (namfBefore x) && (eventCallbackDue x).isSome
  demands x := (eventCallbackDue x).any (goesToUri x)
  respected := { sent := namfAsk .notifyEvents "{}", told := [(newSubscriptionIdentity, false)], follows := some (namfTurn .subscribe "{\"subscription\":{\"eventList\":[{\"type\":\"CONNECTIVITY_STATE_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"c7\",\"nfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14b02\",\"supi\":\"imsi-123450000000001\",\"subsChangeNotifyUri\":\"https://smf1.example.com/notify/8\"}}" 201 "{}") }
  broken := { sent := namfAsk .notifyEvents "{}", told := [(newSubscriptionIdentity, true)], follows := some (namfTurn .subscribe "{\"subscription\":{\"eventList\":[{\"type\":\"CONNECTIVITY_STATE_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"c7\",\"nfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14b02\",\"supi\":\"imsi-123450000000001\",\"subsChangeNotifyUri\":\"https://smf1.example.com/notify/8\"}}" 201 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventNotificationGoesToItsUri.watch : Watch eventNotificationGoesToItsUri where read := amfMessages "event notification goes to its uri"

/-- A request to one of the five services is for a method or a custom operation that the tables give for its resource (`namfRows`). The resources of Namf_EventExposure, the two documents of Namf_MT and the collection of broadcast contexts have no custom operation; the collection of UE contexts of Namf_MT, the UE context of Namf_Location and the handler of N2 messages have no standard method; and no service has a custom operation without a resource. OPTIONS, which serves HTTP itself, is not judged. -/
abbrev namfResourcesHaveOnlyTheirOperations : Rule (AmfSent "namf resources have only their operations") where
  sources := [⟨"29.518", "6.2.3.1"⟩, ⟨"29.518", "6.2.3.2.4"⟩, ⟨"29.518", "6.2.3.3.4"⟩, ⟨"29.518", "6.2.3.4.4"⟩, ⟨"29.518", "6.2.3.5.4"⟩, ⟨"29.518", "6.2.4"⟩, ⟨"29.518", "6.3.3.1"⟩,
    ⟨"29.518", "6.3.3.2.4"⟩, ⟨"29.518", "6.3.3.3.4"⟩, ⟨"29.518", "6.3.3.4.3"⟩, ⟨"29.518", "6.3.3.4.4.1"⟩, ⟨"29.518", "6.3.4"⟩, ⟨"29.518", "6.4.3.1"⟩, ⟨"29.518", "6.4.3.2.3"⟩,
    ⟨"29.518", "6.4.3.2.4.1"⟩, ⟨"29.518", "6.4.4"⟩, ⟨"29.518", "6.5.3.1"⟩, ⟨"29.518", "6.5.3.2.4"⟩, ⟨"29.518", "6.5.3.3.4.1"⟩, ⟨"29.518", "6.5.4"⟩, ⟨"29.518", "6.6.3.1"⟩, ⟨"29.518", "6.6.3.1.3"⟩,
    ⟨"29.518", "6.6.3.1.4.1"⟩, ⟨"29.518", "6.6.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && namfServices.any (fun s => (afterSegment s.api x.request.path).isSome) && x.request.method != "OPTIONS"
  demands x := namfServices.any fun s => (s.opOf x.request []).isSome
  respected := { sent := namfAsk .unsubscribe }
  broken := { sent := { namfAsk .unsubscribe with request := { (namfAsk .unsubscribe).request with method := "PUT" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfResourcesHaveOnlyTheirOperations.watch : Watch namfResourcesHaveOnlyTheirOperations where read := amfMessages "namf resources have only their operations"

/-- In the URI of a request to one of the five services, the name of the API is followed by the version `v1`. The names are `namf-evts`, `namf-mt`, `namf-loc`, `namf-mbs-bc` and `namf-mbs-comm`. -/
abbrev namfApisHaveTheirVersion : Rule (AmfSent "namf apis have their version") where
  sources := [⟨"29.518", "6.2.1"⟩, ⟨"29.518", "6.2.3.2.2"⟩, ⟨"29.518", "6.2.3.3.2"⟩, ⟨"29.518", "6.2.3.4.2"⟩, ⟨"29.518", "6.2.3.5.2"⟩, ⟨"29.518", "6.3.1"⟩, ⟨"29.518", "6.3.3.2.2"⟩,
    ⟨"29.518", "6.3.3.3.2"⟩, ⟨"29.518", "6.3.3.4.2"⟩, ⟨"29.518", "6.4.1"⟩, ⟨"29.518", "6.4.3.2.2"⟩, ⟨"29.518", "6.5.1"⟩, ⟨"29.518", "6.5.3.2.2"⟩, ⟨"29.518", "6.5.3.3.2"⟩, ⟨"29.518", "6.6.1"⟩,
    ⟨"29.518", "6.6.3.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && namfServices.any fun s => (afterSegment s.api x.request.path).isSome
  demands x := namfServices.any fun s => (afterSegment s.api x.request.path).any fun r => r.head? == some "v1"
  respected := { sent := namfAsk .unsubscribe }
  broken := { sent := { namfAsk .unsubscribe with request := { (namfAsk .unsubscribe).request with path := ["namf-evts", "v2", "subscriptions", "s7"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfApisHaveTheirVersion.watch : Watch namfApisHaveTheirVersion where read := amfMessages "namf apis have their version"

/-- The requests to create, modify or end a subscription to events, to make a UE reachable, and to create or release a broadcast context have no query parameters. -/
abbrev mostNamfRequestsHaveNoQuery : Rule (AmfSent "most namf requests have no query") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants [.subscribe, .modify, .unsubscribe, .subscribeSet, .modifySet, .unsubscribeSet, .enableReachability, .createBroadcast, .releaseBroadcast] && x.byNf
  demands x := x.request.query.isNone
  respected := { sent := namfAsk .unsubscribe }
  broken := { sent := namfAsk .unsubscribe (query := some "all=true") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostNamfRequestsHaveNoQuery.watch : Watch mostNamfRequestsHaveNoQuery where read := amfMessages "most namf requests have no query"

/-- What an operation creates, with its path: the subscriptions to events and the broadcast contexts.
From: 29.518 6.2.3.2.3.1, 29.518 6.2.3.4.3.1, 29.518 6.5.3.2.3.1 -/
def namfCreatedPaths : List (NamfOp × List String) := [(.subscribe, ["subscriptions", "*"]), (.subscribeSet, ["set-subscriptions", "*"]), (.createBroadcast, ["mbs-contexts", "*"])]
def isNamfCreatedPath (o : NamfOp) (p : List String) : Bool := match afterSegment o.service.api p with | some ("v1" :: r) => namfCreatedPaths.any (fun (k, w) => k == o && fitsPath w r) && r.getLast? != some "" | _ => false
/-- The part of a path that names the resource: what comes after the version, without the name of a custom operation. -/
def namedResource (o : NamfOp) (p : List String) : Option (List String) := (afterSegment o.service.api p).map fun r => if o == .updateBroadcast then r.dropLast else r

/-- A request to modify or end a subscription to events, or to update or release a broadcast context, has in its URI the identity of this resource: the path is the one that the Location header gave when it was created. -/
abbrev createdNamfResourceIsAddressedByItsUri : Rule (AmfSent "created namf resource is addressed by its uri") where
  sources := [⟨"29.518", "6.2.3.3.2"⟩, ⟨"29.518", "6.2.3.5.2"⟩, ⟨"29.518", "6.5.3.3.2"⟩, ⟨"29.518", "6.5.3.3.4.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants [.modify, .unsubscribe, .modifySet, .unsubscribeSet, .updateBroadcast, .releaseBroadcast] && x.byNf && (placeBefore x).isSome && (namfBefore x).any fun o => namfCreatedPaths.any (·.1 == o)
  demands x := (placeBefore x).any fun p => x.namf.any fun o => (afterSegment o.service.api p).isSome && afterSegment o.service.api p == namedResource o x.request.path
  respected := { sent := namfAsk .unsubscribe, follows := some (namfTurn .subscribe "{\"subscription\":{\"eventList\":[{\"type\":\"CONNECTIVITY_STATE_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"c7\",\"nfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14b02\",\"supi\":\"imsi-123450000000001\"}}" 201 "{}" [("location", "https://amf1.example.com/namf-evts/v1/subscriptions/s7")]) }
  broken := { sent := namfAsk .unsubscribe (ids := ["s8"]), follows := some (namfTurn .subscribe "{\"subscription\":{\"eventList\":[{\"type\":\"CONNECTIVITY_STATE_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/notify/7\",\"notifyCorrelationId\":\"c7\",\"nfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14b02\",\"supi\":\"imsi-123450000000001\"}}" 201 "{}" [("location", "https://amf1.example.com/namf-evts/v1/subscriptions/s7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdNamfResourceIsAddressedByItsUri.watch : Watch createdNamfResourceIsAddressedByItsUri where read := amfMessages "created namf resource is addressed by its uri"

/-- The resources of the five services with their archetype of 29.501: a document (C.1) or a collection (C.2). The individual broadcast context is a document, although its clause gives C.2 as the place of this archetype. The handler of N2 messages has none.
From: 29.518 6.2.3.1, 29.518 6.3.3.1, 29.518 6.4.3.1, 29.518 6.5.3.1 -/
def namfArchetypes : List (String × String) := [("Subscriptions collection of Namf_EventExposure", "collection"), ("Individual subscription of Namf_EventExposure", "document"), ("AMF set level bulk subscriptions collection", "collection"), ("Individual AMF set level bulk subscription", "document"),
  ("ueReachInd", "document"), ("ueContext", "document"), ("ueContexts collection", "collection"), ("Individual UE Context of Namf_Location", "document"), ("Broadcast MBS session contexts collection", "collection"), ("Individual broadcast MBS session context", "document")]

/-- Each resource of the five services is built as its archetype of 29.501 says (`namfArchetypes`): as a collection for the two sets of subscriptions to events, the UE contexts of Namf_MT and the broadcast contexts; as a document for each single subscription and broadcast context, for the reachability and the context of a UE, and for the UE context of Namf_Location. `about`: the resource; `known`: the archetype that the AMF gives it. -/
abbrev namfResourcesFollowTheirArchetype : Rule (AmfDeed "namf resources follow their archetype") where
  sources := [⟨"29.518", "6.2.3.2.1"⟩, ⟨"29.518", "6.2.3.3.1"⟩, ⟨"29.518", "6.2.3.4.1"⟩, ⟨"29.518", "6.2.3.5.1"⟩, ⟨"29.518", "6.3.3.2.1"⟩, ⟨"29.518", "6.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.1"⟩,
    ⟨"29.518", "6.4.3.2.1"⟩, ⟨"29.518", "6.5.3.2.1"⟩, ⟨"29.518", "6.5.3.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.deed == "builds a resource by an archetype of 29.501" && x.done && namfArchetypes.any (·.1 == x.about) && !(x.knows "archetype").isEmpty
  demands x := (x.knows "archetype").all fun t => namfArchetypes.contains (x.about, t)
  respected := { nfType := "AMF", deed := "builds a resource by an archetype of 29.501", about := "ueReachInd", known := [("archetype", "document")], done := true }
  broken := { nfType := "AMF", deed := "builds a resource by an archetype of 29.501", about := "ueReachInd", known := [("archetype", "collection")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfResourcesFollowTheirArchetype.watch : Watch namfResourcesFollowTheirArchetype where read := amfDeeds "namf resources follow their archetype"

/-! ## The UE in the URI -/

/-- The identity of the UE in the path of a request to the services for reachability and location. -/
def ueNamedIn (path : List String) : Option String := match afterSegment reachService.api path, afterSegment locationService.api path with
  | some (_ :: "ue-contexts" :: i :: _), _ => if i == "enable-group-reachability" then none else some i | _, some (_ :: i :: _) => some i | _, _ => none
/-- What sort of identity it is, by its beginning. A PEI may also be written in another way, which its beginning does not tell. -/
def ueSort (i : String) : Option String := if fitsType "Supi" (.string i) then some "SUPI" else if ["imei-", "imeisv-", "mac-", "eui-"].any (Nrf.startsWithText i) then some "PEI" else if ["msisdn-", "extid-"].any (Nrf.startsWithText i) then some "GPSI" else none
def ueSortOf {a : String} (x : AmfSent a) : Option String := (ueNamedIn x.request.path).bind ueSort

/-- The `ueContextId` in the URI of a request to make a UE reachable, or for the information with which its terminating domain is selected, is the SUPI of the UE, in the form of the type Supi. -/
abbrev reachableUeIsNamedByItsSupi : Rule (AmfSent "reachable ue is named by its supi") where
  sources := [⟨"29.518", "6.3.3.2.1"⟩, ⟨"29.518", "6.3.3.2.2"⟩, ⟨"29.518", "6.3.3.3.1"⟩, ⟨"29.518", "6.3.3.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants [.enableReachability, .provideDomain] && x.byNf && (ueNamedIn x.request.path).isSome
  demands x := ueSortOf x == some "SUPI"
  respected := { sent := namfAsk .provideDomain }
  broken := { sent := namfAsk .provideDomain (ids := ["imei-012345678901234"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachableUeIsNamedByItsSupi.watch : Watch reachableUeIsNamedByItsSupi where read := amfMessages "reachable ue is named by its supi"

/-- The `ueContextId` in the URI of a request for the location that the network provides, or to cancel a location, is the SUPI or the PEI of the UE, and no GPSI. -/
abbrev locatedUeIsNamedByItsSupiOrPei : Rule (AmfSent "located ue is named by its supi or pei") where
  sources := [⟨"29.518", "6.4.3.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.1"⟩, ⟨"29.518", "6.4.3.2.4.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants [.provideLocation, .cancelLocation] && x.byNf && (ueSortOf x).isSome
  demands x := [some "SUPI", some "PEI"].contains (ueSortOf x)
  respected := { sent := namfAsk .provideLocation "{}" (ids := ["imei-012345678901234"]) }
  broken := { sent := namfAsk .provideLocation "{}" (ids := ["msisdn-33612345678"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locatedUeIsNamedByItsSupiOrPei.watch : Watch locatedUeIsNamedByItsSupiOrPei where read := amfMessages "located ue is named by its supi or pei"

/-- The `ueContextId` in the URI of a request for a position is the SUPI or the PEI of the UE, or its GPSI, which only an AMF with the feature POSGPSI takes. -/
abbrev positionedUeIsNamedByItsSupiOrPei : Rule (AmfSent "positioned ue is named by its supi or pei") where
  sources := [⟨"29.518", "6.4.3.2.2"⟩, ⟨"29.518", "6.4.3.2.4.2.1"⟩, ⟨"29.518", "6.4.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants [.providePosition] && x.byNf && (ueSortOf x).isSome && (ueSortOf x != some "GPSI" || x.isNot "the AMF supports POSGPSI")
  demands x := [some "SUPI", some "PEI"].contains (ueSortOf x)
  respected := { sent := namfAsk .providePosition "{}", told := [("the AMF supports POSGPSI", false)] }
  broken := { sent := namfAsk .providePosition "{}" (ids := ["msisdn-33612345678"]), told := [("the AMF supports POSGPSI", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positionedUeIsNamedByItsSupiOrPei.watch : Watch positionedUeIsNamedByItsSupiOrPei where read := amfMessages "positioned ue is named by its supi or pei"

/-- When the AMF supports POSGPSI, the `ueContextId` in the URI of a request for a position may be the GPSI of the UE. -/
abbrev positionedUeMayBeNamedByItsGpsi : Rule (AmfSent "positioned ue may be named by its gpsi") where
  sources := [⟨"29.518", "6.4.3.2.2"⟩, ⟨"29.518", "6.4.3.2.4.2.1"⟩, ⟨"29.518", "6.4.8"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.wants [.providePosition] && x.byNf && x.is "the AMF supports POSGPSI"
  demands x := ueSortOf x == some "GPSI"
  respected := { sent := namfAsk .providePosition "{}" (ids := ["msisdn-33612345678"]), told := [("the AMF supports POSGPSI", true)] }
  broken := { sent := namfAsk .providePosition "{}", told := [("the AMF supports POSGPSI", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positionedUeMayBeNamedByItsGpsi.watch : Watch positionedUeMayBeNamedByItsGpsi where read := amfMessages "positioned ue may be named by its gpsi"

/-! ## The query of the request for the information of a UE -/

/-- The query parameters of the request for the information of a UE. -/
def askedWith {a : String} (x : AmfSent a) : List (String × String) := Nssf.queryOf x.request
def askedFor {a : String} (x : AmfSent a) (name : String) : List String := (askedWith x).filterMap fun (n, v) => if n == name then some v else none

/-- The request for the information of a UE has the query parameter `info-class` once, with the class of information that is wanted. The one class is TADS, for the selection of the domain of a terminating IMS voice call. -/
abbrev informationIsAskedByItsClass : Rule (AmfSent "information is asked by its class") where
  sources := [⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.6.3.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants [.provideDomain] && x.byNf
  demands x := askedFor x "info-class" == ["TADS"]
  respected := { sent := namfAsk .provideDomain }
  broken := { sent := namfAsk .provideDomain (query := none) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informationIsAskedByItsClass.watch : Watch informationIsAskedByItsClass where read := amfMessages "information is asked by its class"

/-- The query parameters that a circumstance calls for. -/
def conditionalParameters : List (String × String) := [("supported-features", someFeatureSupported), ("old-guami", plannedRemoval)]

/-- The request for the information of a UE has the query parameter `supported-features` when the consumer supports a feature of the service, and `old-guami` when the UE belongs to an AMF that a planned removal made unavailable and the request goes to the target AMF. -/
abbrev conditionalParametersAreGiven : Rule (AmfSent "conditional parameters are given") where
  sources := [⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants [.provideDomain] && x.byNf && conditionalParameters.any fun (_, c) => x.is c
  demands x := conditionalParameters.all fun (n, c) => !x.is c || (askedFor x n).length == 1
  respected := { sent := namfAsk .provideDomain (query := some "info-class=TADS&supported-features=3"), told := [(someFeatureSupported, true)] }
  broken := { sent := namfAsk .provideDomain, told := [(someFeatureSupported, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalParametersAreGiven.watch : Watch conditionalParametersAreGiven where read := amfMessages "conditional parameters are given"

/-- In the request for the information of a UE, `supported-features` is a mask of features, and `old-guami` a GUAMI in JSON. Each stands at most once. -/
abbrev parametersOfTheInformationHaveTheirType : Rule (AmfSent "parameters of the information have their type") where
  sources := [⟨"29.518", "6.3.3.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants [.provideDomain] && x.byNf && conditionalParameters.any fun (n, _) => !(askedFor x n).isEmpty
  demands x := (askedFor x "supported-features").length ≤ 1 && (askedFor x "old-guami").length ≤ 1 && (askedFor x "supported-features").all (fun v => fitsType "SupportedFeatures" (.string v)) && (askedFor x "old-guami").all fun v => fitsType "Guami" (readJson v)
  respected := { sent := namfAsk .provideDomain (query := some "info-class=TADS&supported-features=3") }
  broken := { sent := namfAsk .provideDomain (query := some "info-class=TADS&supported-features=xyz") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersOfTheInformationHaveTheirType.watch : Watch parametersOfTheInformationHaveTheirType where read := amfMessages "parameters of the information have their type"

/-- The body of the request to make a UE reachable has REACHABLE as its `reachability`. -/
abbrev reachabilityIsAskedAsReachable : Rule (AmfSent "reachability is asked as reachable") where
  sources := [⟨"29.518", "6.3.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants [.enableReachability] && x.byNf
  demands x := textAt x.json "reachability" == some "REACHABLE"
  respected := { sent := namfAsk .enableReachability "{\"reachability\":\"REACHABLE\"}" }
  broken := { sent := namfAsk .enableReachability "{\"reachability\":\"UNREACHABLE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachabilityIsAskedAsReachable.watch : Watch reachabilityIsAskedAsReachable where read := amfMessages "reachability is asked as reachable"

/-! ## Bodies and success -/

/-- The body is of a data type that the table of its operation has for it (`namfBodies`). -/
def hasNamfBody {a : String} (x : AmfSent a) : Bool := x.namf.any fun o => (o.service.formsOf o.name x.status).any fun f => o.service.book.fitsIn 24 f x.json
/-- The table of the operation has a body for the request, or for this success. -/
def takesNamfBody {a : String} (x : AmfSent a) : Bool := x.status < 300 && x.namf.any fun o => !(o.service.formsOf o.name x.status).isEmpty

/-- A request or a success of one of the five services has the body that the table of its operation asks for (`namfBodies`), alone or as the JSON part of a multipart message. A change of a subscription to events is a list of changes of the events or of the group, or one change of the options. -/
abbrev namfMessagesHaveTheirBody : Rule (AmfSent "namf messages have their body") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩,
    ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩, ⟨"29.518", "6.4.3.2.4.4.2"⟩,
    ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩, ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.byNf && takesNamfBody x
  demands x := hasNamfBody x
  respected := { sent := namfAsk .enableReachability "{\"reachability\":\"REACHABLE\"}" }
  broken := { sent := namfAsk .enableReachability "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfMessagesHaveTheirBody.watch : Watch namfMessagesHaveTheirBody where read := amfMessages "namf messages have their body"

/-- There is no body in a request to end a subscription to events, to release a broadcast context or for the information of a UE, nor in an answer 204. -/
abbrev someNamfMessagesHaveNoBody : Rule (AmfSent "some namf messages have no body") where
  sources := [⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩, ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.byNf && x.namf.isSome && (x.wants [.unsubscribe, .unsubscribeSet, .releaseBroadcast, .provideDomain] || x.status == 204)
  demands x := x.sent.body.isEmpty
  respected := { sent := namfAnswer .unsubscribe 204 }
  broken := { sent := namfAnswer .unsubscribe 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someNamfMessagesHaveNoBody.watch : Watch someNamfMessagesHaveNoBody where read := amfMessages "some namf messages have no body"

/-- The status codes of a success. -/
def NamfOp.successes : NamfOp → List Nat
  | .subscribe | .subscribeSet | .createBroadcast => [201] | .modify | .modifySet | .enableReachability | .provideDomain | .enableGroup | .provideLocation | .transferMulticast => [200]
  | .providePosition | .updateBroadcast | .notifyBroadcast => [200, 204] | .unsubscribe | .unsubscribeSet | .notifyEvents | .notifyReachability | .cancelLocation | .notifyLocation | .releaseBroadcast | .notifyMulticast => [204]

/-- A request of the five services that succeeds is answered with the code of its operation (`successes`): 201 when a subscription to events or a broadcast context is created; 200 when a subscription is modified, for the reachability of a UE or of a group, for the information and the location of a UE, and for N2 information of a multicast session; 200 or 204 for a position, an update of a broadcast context and the notification of its status; 204 when a subscription, a location or a broadcast context ends, and for the other notifications. -/
abbrev namfSuccessHasItsCode : Rule (AmfSent "namf success has its code") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.namf.isSome && (x.succeeds || x.is "the request is fulfilled")
  demands x := x.namf.any fun o => o.successes.contains x.status
  respected := { sent := namfAnswer .unsubscribe 204 }
  broken := { sent := namfAnswer .unsubscribe 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfSuccessHasItsCode.watch : Watch namfSuccessHasItsCode where read := amfMessages "namf success has its code"

/-- A success to a request for a position, to an update of a broadcast context or to the notification of its status is 200 when there is information to return, and 204 when there is none. -/
abbrev answerHasContentWhenThereIsSome : Rule (AmfSent "answer has content when there is some") where
  sources := [⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.yields [.providePosition, .updateBroadcast, .notifyBroadcast] && x.byNf && (x.is "there is information to return" || x.isNot "there is information to return")
  demands x := x.status == if x.is "there is information to return" then 200 else 204
  respected := { sent := namfAnswer .providePosition 204, told := [("there is information to return", false)] }
  broken := { sent := namfAnswer .providePosition 200 "{}", told := [("there is information to return", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerHasContentWhenThereIsSome.watch : Watch answerHasContentWhenThereIsSome where read := amfMessages "answer has content when there is some"

/-- The answer 201 to the creation of a subscription to events or of a broadcast context has a Location header with the URI of the new resource (`namfCreatedPaths`). -/
abbrev createdNamfResourceIsAtItsUri : Rule (AmfSent "created namf resource is at its uri") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.2"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.namfReplies [.subscribe, .subscribeSet, .createBroadcast] && x.byAmf && x.status == 201
  demands x := ((x.header "location").bind Http.Uri.read).any fun u => x.namf.any (isNamfCreatedPath · u.path)
  respected := { sent := namfAnswer .subscribe 201 "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c7\",\"nfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14b02\",\"supi\":\"imsi-123450000000001\"},\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\"}" (headers := [("location", "https://amf1.example.com/namf-evts/v1/subscriptions/s7")]) }
  broken := { sent := namfAnswer .subscribeSet 201 "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c7\",\"nfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14b02\",\"supi\":\"imsi-123450000000001\"},\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\"}" (headers := [("location", "https://amf1.example.com/namf-evts/v1/subscriptions/s7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdNamfResourceIsAtItsUri.watch : Watch createdNamfResourceIsAtItsUri where read := amfMessages "created namf resource is at its uri"

/-- The notifications that an AMF owes, each with its occasion. -/
def notificationDuties : List CommonDuty := [
  ⟨"notifies the state of the event to the callback URI of the subscription", [["the consumer is subscribed to the event", "the AMF knows that the state of the event changed"]]⟩,
  ⟨"notifies which UEs of the group are reachable and which do not answer the paging", [["the consumer gave reachabilityNotifyUri for the group", "a UE of the group is reachable or does not answer the paging"]]⟩]

/-- The AMF notifies what it owes (`notificationDuties`), with the mechanism for subscriptions of 29.501: the state of an event to the consumer that subscribed to it, when the AMF learns that it changed; and the UEs of a group that are reachable or do not answer the paging, to the consumer that gave a URI for it and is thereby subscribed. -/
abbrev owedNotificationIsSent : Rule (AmfDeed "owed notification is sent") where
  sources := [⟨"29.518", "6.2.5.2"⟩, ⟨"29.518", "6.3.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue notificationDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the state of the event to the callback URI of the subscription", told := [("the consumer is subscribed to the event", true), ("the AMF knows that the state of the event changed", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the state of the event to the callback URI of the subscription", told := [("the consumer is subscribed to the event", true), ("the AMF knows that the state of the event changed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def owedNotificationIsSent.watch : Watch owedNotificationIsSent where read := amfDeeds "owed notification is sent"

end FiveG.Amf
