import FiveG.Amf.Communication
import FiveG.Amf.MulticastTypes

/-! The five other services of the AMF, as `FiveG/Amf/Node.lean` needs them: Namf_EventExposure, Namf_MT, Namf_Location, Namf_MBSBroadcast and Namf_MBSCommunication (29.518 6.2 to 6.6). Each has its operations, with their methods and resources, the types of their bodies, its data types, and what a message says of the values in it. What the five have in common is then stated once over the list `namfServices`. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (NrfTurn textAt rootJson)
open FiveG.CommonData
open FiveG.SmPolicy (gives)

/-! ## The operations -/

/-- The operations of the five services as requests, in the order of the services. A subscription to events of one AMF and one to those of an AMF set have operations of their own.
From: 29.518 6.2.3.1, 29.518 6.3.3.1, 29.518 6.4.3.1, 29.518 6.5.3.1, 29.518 6.6.3.1
Differs: FiveG.Amf.CommOp, the operations of Namf_Communication -/
inductive NamfOp where
  | subscribe | modify | unsubscribe | subscribeSet | modifySet | unsubscribeSet | notifyEvents
  | enableReachability | provideDomain | enableGroup | notifyReachability
  | providePosition | provideLocation | cancelLocation | notifyLocation
  | createBroadcast | updateBroadcast | releaseBroadcast | notifyBroadcast
  | transferMulticast | notifyMulticast
deriving DecidableEq

/-- The operations with their names, their methods and the paths of their resources, and the notifications with their names in the header 3gpp-Sbi-Callback: the names of the operations, and those of the OpenAPI file. An operation is named with its service, since several services have one with the same name. -/
def eventRows : List (NamfOp × AmfRow) := [
  (.subscribe, ⟨"Namf_EventExposure_Subscribe", "POST", ["subscriptions"], [], ""⟩), (.modify, ⟨"Namf_EventExposure_Subscribe, to modify", "PATCH", ["subscriptions", "*"], [], ""⟩), (.unsubscribe, ⟨"Namf_EventExposure_Unsubscribe", "DELETE", ["subscriptions", "*"], [], ""⟩),
  (.subscribeSet, ⟨"Namf_EventExposure_Subscribe, for an AMF set", "POST", ["set-subscriptions"], [], ""⟩), (.modifySet, ⟨"Namf_EventExposure_Subscribe, to modify for an AMF set", "PATCH", ["set-subscriptions", "*"], [], ""⟩),
  (.unsubscribeSet, ⟨"Namf_EventExposure_Unsubscribe, for an AMF set", "DELETE", ["set-subscriptions", "*"], [], ""⟩),
  (.notifyEvents, ⟨"Namf_EventExposure_Notify", "POST", [], ["Notify", "onEventReport", "onSubscriptionIdChangeEvtReport"], ""⟩)]
def reachRows : List (NamfOp × AmfRow) := [
  (.enableReachability, ⟨"Namf_MT_EnableUEReachability", "PUT", ["ue-contexts", "*", "ue-reachind"], [], ""⟩), (.provideDomain, ⟨"Namf_MT_ProvideDomainSelectionInfo", "GET", ["ue-contexts", "*"], [], ""⟩),
  (.enableGroup, ⟨"Namf_MT_EnableGroupReachability", "POST", ["ue-contexts", "enable-group-reachability"], [], ""⟩), (.notifyReachability, ⟨"Namf_MT_UEReachabilityInfoNotify", "POST", [], ["UEReachabilityInfoNotify", "reachabilityNotification"], ""⟩)]
def locationRows : List (NamfOp × AmfRow) := [
  (.providePosition, ⟨"Namf_Location_ProvidePositioningInfo", "POST", ["*", "provide-pos-info"], [], ""⟩), (.provideLocation, ⟨"Namf_Location_ProvideLocationInfo", "POST", ["*", "provide-loc-info"], [], ""⟩),
  (.cancelLocation, ⟨"Namf_Location_CancelLocation", "POST", ["*", "cancel-pos-info"], [], ""⟩), (.notifyLocation, ⟨"Namf_Location_EventNotify", "POST", [], ["EventNotify", "onUELocationNotification"], ""⟩)]
def broadcastRows : List (NamfOp × AmfRow) := [
  (.createBroadcast, ⟨"Namf_MBSBroadcast_ContextCreate", "POST", ["mbs-contexts"], [], ""⟩), (.updateBroadcast, ⟨"Namf_MBSBroadcast_ContextUpdate", "POST", ["mbs-contexts", "*", "update"], [], ""⟩),
  (.releaseBroadcast, ⟨"Namf_MBSBroadcast_ContextRelease", "DELETE", ["mbs-contexts", "*"], [], ""⟩), (.notifyBroadcast, ⟨"Namf_MBSBroadcast_ContextStatusNotify", "POST", [], ["ContextStatusNotify", "contextStatusNotification"], ""⟩)]
def multicastRows : List (NamfOp × AmfRow) := [
  (.transferMulticast, ⟨"Namf_MBSCommunication_N2MessageTransfer", "POST", ["n2-messages", "transfer"], [], ""⟩), (.notifyMulticast, ⟨"Namf_MBSCommunication_Notify", "POST", [], ["Notify", "notification"], ""⟩)]
def namfRows : List (NamfOp × AmfRow) := eventRows ++ reachRows ++ locationRows ++ broadcastRows ++ multicastRows
namespace NamfOp
def row (o : NamfOp) : AmfRow := ((namfRows.find? (·.1 == o)).map (·.2)).getD ⟨"", "", [], [], ""⟩
def name (o : NamfOp) : String := o.row.op
def ofName (s : String) : Option NamfOp := (namfRows.find? (·.2.op == s)).map (·.1)
def all : List NamfOp := namfRows.map (·.1)
def isNotification (o : NamfOp) : Bool := o.row.isNotification
end NamfOp
example : NamfOp.all.all (fun o => NamfOp.ofName o.name == some o) = true := by decide +kernel
def eventOps : List NamfOp := eventRows.map (·.1)
def reachOps : List NamfOp := reachRows.map (·.1)
def locationOps : List NamfOp := locationRows.map (·.1)
def broadcastOps : List NamfOp := broadcastRows.map (·.1)
def multicastOps : List NamfOp := multicastRows.map (·.1)

/-! ## The bodies -/

/-- A change of a subscription is a list of changes of its events and members, or one change of its options. -/
def eventChanges : List CommonForm := [.listFrom 1 none (one "AmfUpdateEventSubscriptionItem"), .listFrom 1 (some 1) (one "AmfUpdateEventOptionItem")]
/-- The data types of the bodies, for each operation and for the status of the answer, 0 for the request. Of the errors, only those with a data type of the service stand here. -/
def namfBodies : List (NamfOp × Nat × List CommonForm) :=
  ([.subscribe, .subscribeSet].flatMap fun o => [(o, 0, [one "AmfCreateEventSubscription"]), (o, 201, [one "AmfCreatedEventSubscription"])]) ++
  ([.modify, .modifySet].flatMap fun o => [(o, 0, eventChanges), (o, 200, [one "AmfUpdatedEventSubscription"])]) ++ [(.notifyEvents, 0, [one "AmfEventNotification"]),
    (.enableReachability, 0, [one "EnableUeReachabilityReqData"]), (.enableReachability, 200, [one "EnableUeReachabilityRspData"]), (.enableReachability, 403, [one "ProblemDetailsEnableUeReachability"]), (.enableReachability, 504, [one "ProblemDetailsEnableUeReachability"]),
    (.provideDomain, 200, [one "UeContextInfo"]), (.enableGroup, 0, [one "EnableGroupReachabilityReqData"]), (.enableGroup, 200, [one "EnableGroupReachabilityRspData"]), (.notifyReachability, 0, [one "ReachabilityNotificationData"]),
    (.providePosition, 0, [one "RequestPosInfo"]), (.providePosition, 200, [one "ProvidePosInfoExt"]), (.providePosition, 409, [one "ProblemDetailsProvidePosInfo"]), (.provideLocation, 0, [one "RequestLocInfo"]), (.provideLocation, 200, [one "ProvideLocInfo"]),
    (.cancelLocation, 0, [one "CancelPosInfo"]), (.notifyLocation, 0, [one "NotifiedPosInfoExt"]),
    (.createBroadcast, 0, [one "ContextCreateReqData"]), (.createBroadcast, 201, [one "ContextCreateRspData"]), (.updateBroadcast, 0, [one "ContextUpdateReqData"]), (.updateBroadcast, 200, [one "ContextUpdateRspData"]),
    (.notifyBroadcast, 0, [one "ContextStatusNotification"]), (.notifyBroadcast, 200, [one "ContextStatusNotificationResponse"]),
    (.transferMulticast, 0, [one "MbsN2MessageTransferReqData"]), (.transferMulticast, 200, [one "MbsN2MessageTransferRspData"]), (.notifyMulticast, 0, [one "Notification"])]
def bodiesOf (l : List NamfOp) : List AmfBody := (namfBodies.filter fun (o, _) => l.contains o).map fun (o, s, f) => ⟨o.name, s, f, false⟩

/-! ## What a message says of the values in it -/

/-- The flag under this name is true. -/
def isTrueIn (j : Json) (field : String) : Bool := match j.values field with | .bool b :: _ => b | _ => false
/-- The elements of an array of the value. -/
def elementsIn (j : Json) (field : String) : List Json := match j.values field with | .array l :: _ => l | _ => []
/-- What a subscription tells of its events: how its reports are triggered, once if it has no options, and whether it is for any UE or for a group. -/
def subscriptionPlaces (s : Json) : List (String × Bool) := match s with
  | .object _ => (["ONE_TIME", "CONTINUOUS", "PERIODIC"].map fun t => (triggerIs t, ((textUnder s ["options", "trigger"]).getD "ONE_TIME") == t)) ++ [(targetsAnyUe, isTrueIn s "anyUE"), (targetsGroup, s.has "groupId")]
  | _ => []
/-- What a message of the event exposure service tells of the values in it: whether they are asked for or given, how the events of the subscription are reported and for which UEs, and whether the reports are those of an area of interest. -/
def exposurePlaces (op : String) (status : Nat) (_ own : Json) : List (String × Bool) := match NamfOp.ofName op, status with
  | some .notifyEvents, 0 => let l := elementsIn own "reportList"
    if l.isEmpty then [] else if l.all fun r => textAt r "type" == some "PRESENCE_IN_AOI_REPORT" then [(inAreaReport, true)] else if l.any fun r => textAt r "type" == some "PRESENCE_IN_AOI_REPORT" then [] else [(inAreaReport, false)]
  | some _, 0 => [(inSubscribeRequest, true), (inSubscribeAnswer, false)] ++ ((own.values "subscription").head?.map subscriptionPlaces).getD []
  | some _, _ => [(inSubscribeRequest, false), (inSubscribeAnswer, true)] ++ ((own.values "subscription").head?.map subscriptionPlaces).getD []
  | none, _ => []
/-- What a message of the location service tells of the values in it: what the request asked for. -/
def locationPlaces (op : String) (status : Nat) (asked own : Json) : List (String × Bool) := match NamfOp.ofName op, status with
  | some .providePosition, 0 => [(severalQosClasses, textUnder own ["lcsQoS", "lcsQosClass"] == some "MULTIPLE_QOS")] | some .providePosition, 200 => [(askedIntegrity, asked.has "integrityRequirements")]
  | some .provideLocation, 200 => [(locationAsked, isTrueIn asked "req5gsLoc")] | _, _ => []
/-- What a message of the broadcast service tells of the values in it: whether the N2 information goes to the consumer or answers a notification. -/
def broadcastPlaces (op : String) (status : Nat) (_ _ : Json) : List (String × Bool) := match NamfOp.ofName op with
  | some .notifyBroadcast => [(namesItsRan, true)] | some .createBroadcast | some .updateBroadcast => [(namesItsRan, status != 0)] | _ => []

/-! ## The services -/

def exposureService : AmfService := { api := "namf-evts", callbackApi := "Namf_EventExposure", rows := eventRows.map (·.2), bodies := bodiesOf eventOps, book := exposureBook, places := exposurePlaces }
def reachService : AmfService := { api := "namf-mt", callbackApi := "Namf_MT", rows := reachRows.map (·.2), bodies := bodiesOf reachOps, book := reachBook }
def locationService : AmfService := { api := "namf-loc", callbackApi := "Namf_Location", rows := locationRows.map (·.2), bodies := bodiesOf locationOps, book := locationBook, places := locationPlaces }
def broadcastService : AmfService := { api := "namf-mbs-bc", callbackApi := "Namf_MBSBroadcast", rows := broadcastRows.map (·.2), bodies := bodiesOf broadcastOps, book := broadcastBook, places := broadcastPlaces }
def multicastService : AmfService := { api := "namf-mbs-comm", callbackApi := "Namf_MBSCommunication", rows := multicastRows.map (·.2), bodies := bodiesOf multicastOps, book := multicastBook }
/-- The five services. The name of a service is the one before its callbacks, `callbackApi`. -/
def namfServices : List AmfService := [exposureService, reachService, locationService, broadcastService, multicastService]
def NamfOp.service (o : NamfOp) : AmfService := if eventOps.contains o then exposureService else if reachOps.contains o then reachService else if locationOps.contains o then locationService else if broadcastOps.contains o then broadcastService else multicastService
def serviceNamed (name : String) : Option AmfService := namfServices.find? (·.callbackApi == name)

/-- The message shows an operation that the service does not have: it belongs to another service of the AMF. -/
def isOfAnotherService (s : AmfService) (intent : Option String) (y : SbiSent) : Bool :=
  (match intent with | some o => some o | none => (commService :: namfServices).findSome? fun (t : AmfService) => t.opOf y.request y.asked).any fun o => !s.rows.any (·.op == o)
/-- The values of the types of a service in the messages that the nodes send. Two services may have types with the same name: a value that is announced with a message of another service is left to this one. -/
def valuesInMessagesOf (s : AmfService) (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := (amfSteps es).flatMap fun w => match w.event with
  | .inl x => match x.event with
    | .message _ m => match x.message? with
      | some y => if isOfAnotherService s (w.memory.intents.get? m.exchange) y then [] else (valuesOfMessage s aspect w.memory w.node m.exchange y).map (w.number, ·)
      | none => []
    | _ => []
  | _ => []
def exposureValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := valuesInMessagesOf exposureService aspect es
def reachValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := valuesInMessagesOf reachService aspect es
def locationValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := valuesInMessagesOf locationService aspect es
def broadcastValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := valuesInMessagesOf broadcastService aspect es
def multicastValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := valuesInMessagesOf multicastService aspect es

/-! ## Questions to a message of these services -/

namespace AmfSent
/-- The operation of the request, or of the request that is answered: what its client means, otherwise what the request itself shows. -/
def namf {a : String} (x : AmfSent a) : Option NamfOp := match x.intent with
  | some o => NamfOp.ofName o
  | none => (namfServices.findSome? fun s => s.opOf x.request x.sent.asked).bind NamfOp.ofName
def namfIn {a : String} (x : AmfSent a) (l : List NamfOp) : Bool := x.namf.any l.contains
/-- It asks for one of these operations. -/
def wants {a : String} (x : AmfSent a) (l : List NamfOp) : Bool := x.isRequest && x.namfIn l
/-- It answers one of these operations. -/
def namfReplies {a : String} (x : AmfSent a) (l : List NamfOp) : Bool := !x.isRequest && x.namfIn l
/-- It is a successful answer to one of these operations. -/
def yields {a : String} (x : AmfSent a) (l : List NamfOp) : Bool := x.namfReplies l && x.succeeds
end AmfSent

/-! ## Examples -/

/-- The identity in the path of an example. -/
def NamfOp.ids : NamfOp → List String
  | .modify | .unsubscribe | .modifySet | .unsubscribeSet => ["s7"] | .updateBroadcast | .releaseBroadcast => ["b7"] | _ => ["imsi-123450000000001"]
/-- The message that asks for this operation: of the consumer to the AMF, or of the AMF to the consumer for a notification. -/
def namfAsk (o : NamfOp) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (ids : List String := o.ids) (query : Option String := if o == .provideDomain then some "info-class=TADS" else none) : SbiSent :=
  let y := o.service.askFor o.name ids body headers facts
  { y with request := { y.request with query := query } }
/-- The message that answers the request for this operation. -/
def namfAnswer (o : NamfOp) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (asked : String := "") : SbiSent := o.service.answerFor o.name o.ids status body headers facts asked
/-- An exchange of this operation, on which another one rests. -/
def namfTurn (o : NamfOp) (body : String) (status : Nat) (answer : String) (headers : List (String × String) := []) : NrfTurn := ⟨(namfAsk o body).request, some (amfResponse status answer headers)⟩

/-- Each operation is read back from an example of its request, and belongs to its service alone. -/
example : NamfOp.all.all (fun o => ({ sent := namfAsk o } : AmfSent "").namf == some o && ((commService :: namfServices).filter fun (s : AmfService) => (s.opOf (namfAsk o).request (namfAsk o).asked).isSome).length == 1) = true := by decide +kernel

end FiveG.Amf
