import FiveG.Amf.Api
import FiveG.Amf.Errors

/-! What the rules on the procedures of the services of the AMF have in common (29.518 5): the services beside the communication service, each with its operations, and the tables of what a message contains, of the codes of its success and of those of its failure. A procedure of this clause is told by an operation, whose names are those of `commRows` and of the tables below. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (rootJson textAt)
open FiveG.CommonData

/-! ## The other services -/

/-- A service with its operations alone: these rules read attributes by their names, without a table of types. -/
def plainService (api callbackApi : String) (rows : List AmfRow) : AmfService := { api := api, callbackApi := callbackApi, rows := rows, bodies := [], book := commBook }
/-- Namf_EventExposure. Subscriptions of an AMF set are resources of their own. -/
def eventProcedures : AmfService := plainService "namf-evts" "Namf_EventExposure" [
  ⟨"Event Subscribe", "POST", ["subscriptions"], [], ""⟩, ⟨"Event Subscribe, to change a subscription", "PATCH", ["subscriptions", "*"], [], ""⟩, ⟨"Event Unsubscribe", "DELETE", ["subscriptions", "*"], [], ""⟩,
  ⟨"Event Subscribe for an AMF set", "POST", ["set-subscriptions"], [], ""⟩, ⟨"Event Subscribe for an AMF set, to change a subscription", "PATCH", ["set-subscriptions", "*"], [], ""⟩,
  ⟨"Event Unsubscribe for an AMF set", "DELETE", ["set-subscriptions", "*"], [], ""⟩, ⟨"Event Notify", "POST", [], ["Notify", "onEventReport", "onSubscriptionIdChangeEvtReport"], ""⟩]
/-- Namf_MT. -/
def reachProcedures : AmfService := plainService "namf-mt" "Namf_MT" [
  ⟨"EnableUEReachability", "PUT", ["ue-contexts", "*", "ue-reachind"], [], ""⟩, ⟨"ProvideDomainSelectionInfo", "GET", ["ue-contexts", "*"], [], ""⟩, ⟨"EnableGroupReachability", "POST", ["ue-contexts", "enable-group-reachability"], [], ""⟩,
  ⟨"UEReachabilityInfoNotify", "POST", [], ["UEReachabilityInfoNotify", "reachabilityNotification"], ""⟩]
/-- Namf_Location. -/
def locationProcedures : AmfService := plainService "namf-loc" "Namf_Location" [
  ⟨"ProvidePositioningInfo", "POST", ["*", "provide-pos-info"], [], ""⟩, ⟨"ProvideLocationInfo", "POST", ["*", "provide-loc-info"], [], ""⟩, ⟨"CancelLocation", "POST", ["*", "cancel-pos-info"], [], ""⟩,
  ⟨"Location EventNotify", "POST", [], ["EventNotify", "onUELocationNotification"], ""⟩]
/-- Namf_MBSBroadcast. -/
def broadcastProcedures : AmfService := plainService "namf-mbs-bc" "Namf_MBSBroadcast" [
  ⟨"Broadcast ContextCreate", "POST", ["mbs-contexts"], [], ""⟩, ⟨"Broadcast ContextUpdate", "POST", ["mbs-contexts", "*", "update"], [], ""⟩, ⟨"Broadcast ContextRelease", "DELETE", ["mbs-contexts", "*"], [], ""⟩,
  ⟨"Broadcast ContextStatusNotify", "POST", [], ["ContextStatusNotify", "contextStatusNotification"], ""⟩]
/-- Namf_MBSCommunication. -/
def multicastProcedures : AmfService := plainService "namf-mbs-com" "Namf_MBSCommunication" [
  ⟨"Multicast N2MessageTransfer", "POST", ["n2-messages", "transfer"], [], ""⟩, ⟨"Multicast Notify", "POST", [], ["Notify", "notification"], ""⟩]
/-- Namf_AIoT. -/
def ambientProcedures : AmfService := plainService "namf-aiot" "Namf_AIoT" [
  ⟨"AIoT MessageDelivery", "POST", ["transfer"], [], ""⟩, ⟨"AIoT Notify", "POST", [], ["Notify", "AIoTInformationNotif"], ""⟩]
def procedureServices : List AmfService := [commService, eventProcedures, reachProcedures, locationProcedures, broadcastProcedures, multicastProcedures, ambientProcedures]
def servesProcedure (s : AmfService) (op : String) : Bool := s.rows.any (·.op == op)
def serviceOfProcedure (op : String) : AmfService := (procedureServices.find? (servesProcedure · op)).getD commService

/-! ## What a message contains -/

/-- A value at the end of a way through the JSON value of a message, `"*"` for each element of an array or a map; an empty text stands for any value. A way that begins with `(header)` leads to a header.
From: none, it is how these tables point into a message -/
abbrev Mark := List String × String
/-- What a message contains in some cases. `status`: 0 for the request; `cases`: what its sender knows, as alternatives of conjunctions; `shows`, `asks`: what the message itself, and the request that it answers, have to show; `way`: the place that it has; `values`: when they are given, one of them stands there.
From: 29.518 5
Differs: FiveG.Amf.AmfBody, which gives the types of a body and not what it contains -/
structure ProcedureContent where
  op : String
  status : Nat
  cases : List (List String) := [[]]
  shows : List Mark := []
  asks : List Mark := []
  way : List String
  values : List String := []
/-- The codes of the answer to an operation, in some cases; `asks` as above.
From: 29.518 5
Differs: FiveG.Sbi.StatusSupport, which says for each method which codes a node supports -/
structure ProcedureAnswer where
  op : String
  cases : List (List String)
  asks : List Mark := []
  codes : List Nat
/-- A case in which an operation is refused, with the code and the application error of the answer; `asks` as above.
From: 29.518 5
Differs: FiveG.Amf.CommFailure, whose operations are those of the communication service alone -/
structure ProcedureRefusal where
  op : String
  cases : List (List String)
  asks : List Mark := []
  code : Nat
  cause : String
/-- The codes that the table of an operation lists beside those of success, each with its application errors; `within`: the attribute around the problem details, where there is one, or "error or the body" where the text leaves both.
From: 29.518 5, 29.518 6
Differs: FiveG.Amf.CommFailure, which ties each error to its reason -/
structure ProcedureFailure where
  op : String
  codes : List (Nat × List String)
  within : String := ""

/-- Where a consumer gives the URI for a notification: the notification, the operation in whose request it is, and the way to it. -/
def callbackPlaces : List (String × String × List String) := (callbackSources.map fun (n, b, k) => (n.name, b.name, [k])) ++ [
  ("Event Notify", "Event Subscribe", ["subscription", "eventNotifyUri"]), ("Event Notify", "Event Subscribe", ["subscription", "subsChangeNotifyUri"]),
  ("Event Notify", "Event Subscribe for an AMF set", ["subscription", "eventNotifyUri"]), ("Event Notify", "Event Subscribe for an AMF set", ["subscription", "subsChangeNotifyUri"]),
  ("UEReachabilityInfoNotify", "EnableGroupReachability", ["reachabilityNotifyUri"]), ("Location EventNotify", "ProvidePositioningInfo", ["locationNotificationUri"]), ("Broadcast ContextStatusNotify", "Broadcast ContextCreate", ["notifyUri"]),
  ("Multicast Notify", "Multicast N2MessageTransfer", ["notifyUri"]), ("AIoT Notify", "AIoT MessageDelivery", ["notifUri"])]
/-- It holds what the mark says. -/
def marked (headers : List (String × String)) (j : Json) (m : Mark) : Bool := match m.1 with
  | ["(header)", n] => (headerIn headers n).any fun v => m.2 == "" || v == m.2
  | w => (placesIn w j).any fun | .null => false | v => m.2 == "" || plainText v == m.2
/-- The request is accepted, as its receiver says or as its answer shows.
Differs: FiveG.Pfcp.accepted, which a function of PFCP says of a request on N4 -/
def isAccepted : String := "the request is accepted"
def isRefused : String := "the request fails or is redirected"

namespace AmfSent
/-- The operation of the request, or of the request that is answered, in any service of the AMF: what its client means, otherwise what the request itself shows. -/
def procedure {a : String} (x : AmfSent a) : Option String := match x.intent.filter fun o => procedureServices.any (servesProcedure · o) with
  | some o => some o
  | none => procedureServices.findSome? fun s => s.opOf x.request x.sent.asked
def procedureIn {a : String} (x : AmfSent a) (l : List String) : Bool := x.procedure.any l.contains
def holds {a : String} (x : AmfSent a) (cases : List (List String)) : Bool := cases.any (allHold x.told)
def shows {a : String} (x : AmfSent a) (m : Mark) : Bool := marked x.sent.headers x.json m
def asked {a : String} (x : AmfSent a) (m : Mark) : Bool := marked x.request.headers x.askedJson m
/-- The rows of the table whose case is this message. -/
def contents {a : String} (x : AmfSent a) (l : List ProcedureContent) : List ProcedureContent := let here := l.filter fun r => r.status == x.status && x.holds r.cases
  if here.isEmpty then [] else let op := x.procedure; here.filter fun r => op == some r.op && r.shows.all x.shows && r.asks.all x.asked
/-- It has what the row says. -/
def contains {a : String} (x : AmfSent a) (r : ProcedureContent) : Bool := if r.values.isEmpty then x.shows (r.way, "") else r.values.any fun v => x.shows (r.way, v)
/-- The request succeeds. -/
def isSuccess {a : String} (x : AmfSent a) : Bool := !x.isRequest && (x.succeeds || x.is isAccepted)
/-- The rows of the table for this answer. -/
def answers {a : String} (x : AmfSent a) (l : List ProcedureAnswer) : List ProcedureAnswer := if x.isRequest then [] else let here := l.filter fun r => x.holds r.cases
  if here.isEmpty then [] else let op := x.procedure; here.filter fun r => op == some r.op && r.asks.all x.asked
/-- The request fails or is redirected. -/
def isFailure {a : String} (x : AmfSent a) : Bool := !x.isRequest && (300 ≤ x.status || x.is isRefused)
def failures {a : String} (x : AmfSent a) (l : List ProcedureFailure) : List ProcedureFailure := if x.isFailure then let op := x.procedure; l.filter fun r => op == some r.op else []
/-- The code is one of the table, or an error code that 29.500 makes mandatory for the method, as a note under each table says. -/
def failsAsListed {a : String} (x : AmfSent a) (r : ProcedureFailure) : Bool := r.codes.any (·.1 == x.status) || (400 ≤ x.status && supportOf x.status x.request.method == some .mandatory)
/-- The body has problem details; with a code for which the table has application errors, their cause is one of these, or one that 29.500 has for the code. -/
def explainsFailure {a : String} (x : AmfSent a) (r : ProcedureFailure) : Bool :=
  let problem := if r.within == "" then some x.json else if r.within == "error or the body" then some ((x.json.values "error").headD x.json) else (x.json.values r.within).head?
  let errors := (r.codes.filter (·.1 == x.status)).flatMap (·.2)
  problem.any fun p => p.isObject && (errors.isEmpty || (textAt p "cause").any fun c => errors.contains c || serverCauses.any fun s => s.cause == c && s.codes.contains x.status)
/-- The application error that an answer gives, in its problem details or in those of `error`. -/
def errorGiven {a : String} (x : AmfSent a) : Option String := textAt ((x.json.values "error").headD x.json) "cause"
/-- The rows of the table that are so for this answer, unless it sends its client elsewhere. -/
def refusals {a : String} (x : AmfSent a) (l : List ProcedureRefusal) : List ProcedureRefusal := if x.isRequest || (300 ≤ x.status && x.status < 400) then [] else let here := l.filter fun r => x.holds r.cases
  if here.isEmpty then [] else let op := x.procedure; here.filter fun r => op == some r.op && r.asks.all x.asked
/-- The answer is the one of this case. -/
def refusesAs {a : String} (x : AmfSent a) (r : ProcedureRefusal) : Bool := x.status == r.code && (r.cause == "" || x.errorGiven == some r.cause)
/-- The operation of the exchange on which this one rests, and the JSON value of its request. -/
def procedureBefore {a : String} (x : AmfSent a) : Option (String × Json) := x.follows.bind fun t => (procedureServices.findSome? fun s => s.opOf t.request []).map fun o => (o, rootJson t.request.headers t.request.body)
/-- The URIs that the consumer gave for the notification `o` in the exchange before (`callbackPlaces`). -/
def urisGiven {a : String} (x : AmfSent a) (o : String) : List String := match x.procedureBefore with
  | some (b, j) => (callbackPlaces.filter fun (n, c, _) => n == o && c == b).flatMap fun (_, _, w) => (placesIn w j).filterMap Json.string?
  | none => []
/-- The request has the method of this operation and the path of its resource; for a notification, the path of a URI that the consumer gave for it, when the exchange before is known. -/
def asksAs {a : String} (x : AmfSent a) (o : String) : Bool := let s := serviceOfProcedure o; let w := s.row o; x.request.method == w.method &&
  if w.isNotification then (x.urisGiven o).isEmpty || (x.urisGiven o).any fun u => (Http.Uri.read u).any fun v => v.path == x.request.path else s.hasPath w x.request.path
/-- It asks for one of these operations. -/
def invokes {a : String} (x : AmfSent a) (l : List String) : Bool := x.isRequest && x.byNf && x.procedureIn l
/-- It answers one of these operations. -/
def replies {a : String} (x : AmfSent a) (l : List String) : Bool := !x.isRequest && x.byNf && x.procedureIn l
end AmfSent

/-- The application errors of the communication service for a code, where each reason of the code has one. -/
def commErrors (o : CommOp) (code : Nat) : List String := let l := commFailures.filter fun f => f.ops.contains o && f.status == code
  if l.any (·.cause == "") then [] else (l.map (·.cause)).eraseDups
def commFailureRow (o : CommOp) (within : String := "") : ProcedureFailure := ⟨o.name, o.otherCodes.map fun c => (c, commErrors o c), within⟩

/-! ## Examples -/

/-- The identities in the path of an example. -/
def procedureIds (op : String) : List String := match CommOp.ofName op with | some o => o.ids | none => if servesProcedure broadcastProcedures op then ["b7"] else if servesProcedure eventProcedures op then ["s7"] else ["imsi-123450000000001"]
/-- The message that asks for this operation, of its client to its server. -/
def procedureAsk (op : String) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (ids : List String := procedureIds op) : SbiSent :=
  (serviceOfProcedure op).askFor op ids body headers facts
/-- The message that answers the request for this operation. -/
def procedureAnswer (op : String) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (asked : String := "") (ids : List String := procedureIds op) : SbiSent :=
  (serviceOfProcedure op).answerFor op ids status body headers facts asked

/-- Each operation of the other services is read back from an example of its request. -/
example : (procedureServices.drop 1).all (fun s => s.rows.all fun r => ({ sent := procedureAsk r.op } : AmfSent "").procedure == some r.op) = true := by decide +kernel
/-- The operations of all the services have names of their own. -/
example : (procedureServices.flatMap fun s => s.rows.map (·.op)).Nodup := by decide +kernel

end FiveG.Amf
