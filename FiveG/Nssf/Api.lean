import FiveG.Nssf.Availability
import FiveG.Sbi.Statuses
import FiveG.Sbi.Notifications

/-! What the two APIs of the NSSF have in common: methods and URIs, status codes, errors, redirections, headers, media types and features (29.531 6.1, 6.2, with what clause 5 asks of the same messages). -/
namespace FiveG.Nssf
open FiveG.Sbi
open FiveG.Nrf (textAt elementsAt isTrue objectsIn afterSegment)

/-! ## Methods and URIs -/

/-- The version that comes after the name of an API of the NSSF in a path, with the one that the API has. -/
def versionsIn (path : List String) : List (Option String × String) := [("nnssf-nsselection", "v2"), ("nnssf-nssaiavailability", "v1")].filterMap fun (api, v) => (afterSegment api path).map fun r => (r.head?, v)
/-- The request has the method and the URI of this operation. For a notification, the path and the query are those of the callback URI, if it is known. -/
def fitsOperation {a : String} (x : NssfSent a) (o : NssfOp) : Bool := x.request.method == o.row.method &&
  if o == .notifyEvents then (x.known "callback URI").all fun u => match Http.Uri.read u with | some u => u.path == x.request.path && u.query == x.request.query | none => true
  else o.row.hasPath x.request.path

/-- A request for an operation of the NSSF has its method and the URI of its resource (`nssfRows`, `fitsOperation`): GET on `network-slice-information`; PUT, PATCH or DELETE on the availability document of the NF; POST on the collection of subscriptions; PATCH or DELETE on the subscription; OPTIONS on `nssai-availability`; and for a notification, POST on the callback URI that the consumer gave. -/
abbrev operationsHaveTheirMethodAndUri : Rule (NssfSent "method and URI of an operation") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "5.3.2.3.2"⟩,
    ⟨"29.531", "5.3.2.4.1"⟩, ⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "5.3.2.6.1"⟩, ⟨"29.531", "5.3.2.7.1"⟩, ⟨"29.531", "6.1.1"⟩, ⟨"29.531", "6.1.3.1"⟩, ⟨"29.531", "6.1.3.2.2"⟩, ⟨"29.531", "6.2.1"⟩,
    ⟨"29.531", "6.2.3.1"⟩, ⟨"29.531", "6.2.3.2.2"⟩, ⟨"29.531", "6.2.3.3.2"⟩, ⟨"29.531", "6.2.3.4.2"⟩, ⟨"29.531", "6.2.3.5.2"⟩, ⟨"29.531", "6.2.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.isRequest = true ∧ x.byNf = true ∧ x.intent.isSome = true
  demands x := ∀ o ∈ x.intent, fitsOperation x o = true
  respected := { sent := nssfAsk .askOptions, intent := some .askOptions }
  broken := { sent := nssfAsk .putAvailability, intent := some .patchAvailability }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operationsHaveTheirMethodAndUri.watch : Watch operationsHaveTheirMethodAndUri where read := nssfMessages "method and URI of an operation"

/-- In the URI of a request, the name of the API is followed by its version: "v2" for `nnssf-nsselection`, "v1" for `nnssf-nssaiavailability`. -/
abbrev apiVersionIsTheOneOfTheApi : Rule (NssfSent "version in the URI") where
  sources := [⟨"29.531", "6.1.1"⟩, ⟨"29.531", "6.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ versionsIn x.request.path ≠ []
  demands x := ∀ p ∈ versionsIn x.request.path, p.1 = some p.2
  respected := { sent := nssfAsk .askOptions }
  broken := { sent := { nssfAsk .askOptions with request := { nssfRequest .askOptions with path := ["nnssf-nssaiavailability", "v2", "nssai-availability"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apiVersionIsTheOneOfTheApi.watch : Watch apiVersionIsTheOneOfTheApi where read := nssfMessages "version in the URI"

/-- A request to modify or to delete a subscription goes to the URI that ends with the identity that the NSSF gave to this subscription. -/
abbrev subscriptionIsAddressedByItsId : Rule (NssfSent "subscription in the URI") where
  sources := [⟨"29.531", "5.3.2.3.2"⟩, ⟨"29.531", "5.3.2.4.1"⟩, ⟨"29.531", "6.2.3.4.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.patchSubscription, .deleteSubscription] = true ∧ ∃ t ∈ x.follows, ∃ r ∈ t.response, r.json.has "subscriptionId" = true
  demands x := ∀ t ∈ x.follows, ∀ r ∈ t.response, x.request.path.getLast? = textAt r.json "subscriptionId"
  respected := { sent := nssfAsk .deleteSubscription, follows := some (nssfCreation "{}") }
  broken := { sent := nssfAsk .deleteSubscription, follows := some (nssfCreation "{}" "sub-8") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionIsAddressedByItsId.watch : Watch subscriptionIsAddressedByItsId where read := nssfMessages "subscription in the URI"

/-- The body is empty in a request with GET, DELETE or OPTIONS, and in an answer 204: to the DELETE of availability information or of a subscription, to a PUT or a PATCH, to a notification. An OPTIONS request has no query parameters either. -/
abbrev someMessagesHaveNoBody : Rule (NssfSent "messages without body") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.3.2.3.3"⟩, ⟨"29.531", "6.2.3.4.3.1"⟩, ⟨"29.531", "6.2.3.5.3.1"⟩,
    ⟨"29.531", "6.2.5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.byNf = true ∧ (x.asksFor [.getSliceInformation, .deleteAvailability, .deleteSubscription, .askOptions] = true ∨ x.op.isSome = true ∧ x.isRequest = false ∧ x.status = 204)
  demands x := x.sent.body = [] ∧ (x.asksFor [.askOptions] = true → x.request.query = none)
  respected := { sent := nssfAsk .askOptions }
  broken := { sent := nssfAnswer (nssfAsk .deleteSubscription) 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someMessagesHaveNoBody.watch : Watch someMessagesHaveNoBody where read := nssfMessages "messages without body"

/-! ## Status codes -/

/-- The status codes of a success. After an update, 204 if no availability is authorized any more and 200 otherwise. -/
def codesOfSuccess {a : String} (x : NssfSent a) : List Nat := match x.op with
  | some .getSliceInformation | some .patchSubscription | some .askOptions => [200]
  | some .putAvailability | some .patchAvailability => if x.is .emptyAfterUpdate then [204] else if x.isNot .emptyAfterUpdate then [200] else [200, 204]
  | some .subscribeToEvents => [201]
  | some .deleteAvailability | some .deleteSubscription | some .notifyEvents => [204]
  | none => []

/-- A request that is fulfilled is answered with the code of its operation (`codesOfSuccess`): 200 to GET, to OPTIONS and to the modification of a subscription; 201 to the creation of a subscription; 204 to both kinds of DELETE and to a notification; to a PUT or a PATCH of availability information, 204 if the authorized availability is empty after the update, and 200 otherwise. -/
abbrev successHasTheCodeOfItsOperation : Rule (NssfSent "code of a success") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "5.3.2.3.2"⟩,
    ⟨"29.531", "5.3.2.4.1"⟩, ⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "5.3.2.6.1"⟩, ⟨"29.531", "5.3.2.7.1"⟩, ⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩,
    ⟨"29.531", "6.2.3.2.3.3"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.3.1"⟩, ⟨"29.531", "6.2.3.4.3.2"⟩, ⟨"29.531", "6.2.3.5.3.1"⟩, ⟨"29.531", "6.2.5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.op.isSome = true ∧ x.isRequest = false ∧ x.byNf = true ∧ (x.is .succeeded = true ∨ x.succeeds = true)
  demands x := x.status ∈ codesOfSuccess x
  respected := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 204 "", told := [(.emptyAfterUpdate, true)] }
  broken := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 204 "", told := [(.emptyAfterUpdate, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successHasTheCodeOfItsOperation.watch : Watch successHasTheCodeOfItsOperation where read := nssfMessages "code of a success"

/-- A reason for which a request fails, with the operations concerned, the status code, the application error, and whether the text demands to give this error as `cause` or only allows it.
From: 29.531 6.1.3.2.3.1, 29.531 6.1.7.3, 29.531 6.2.3, 29.531 6.2.5.2.3.1, 29.531 6.2.7.3 -/
structure NssfFailure where
  reason : NssfCondition
  ops : List NssfOp
  status : Nat
  cause : String
  causeDue : Bool

def nssfFailures : List NssfFailure := [
  ⟨.noSliceFound, [.getSliceInformation], 403, "SNSSAI_NOT_SUPPORTED", true⟩, ⟨.notAuthorized, [.getSliceInformation, .putAvailability, .patchAvailability], 403, "NOT_AUTHORIZED", true⟩,
  ⟨.snssaiNotSupported, [.putAvailability, .patchAvailability], 403, "SNSSAI_NOT_SUPPORTED", true⟩, ⟨.notAuthorized, [.subscribeToEvents], 403, "NOT_AUTHORIZED", false⟩,
  ⟨.availabilityUnknown, [.patchAvailability, .deleteAvailability], 404, "RESOURCE_NOT_FOUND", false⟩, ⟨.subscriptionUnknown, [.patchSubscription], 404, "SUBSCRIPTION_NOT_FOUND", false⟩,
  ⟨.subscriptionUnknown, [.deleteSubscription], 404, "", false⟩, ⟨.noEventSupported, [.subscribeToEvents], 501, "UNSUPPORTED_EVENT_TYPE", false⟩,
  ⟨.contextMissing, [.notifyEvents], 400, "RESOURCE_CONTEXT_NOT_FOUND", false⟩, ⟨.callbackUnknown, [.notifyEvents], 404, "RESOURCE_URI_STRUCTURE_NOT_FOUND", false⟩]
/-- The rows of the reasons that the answering node knows to hold. A GET with an S-NSSAI that is not supported counts as one for which no slice is found, unless a default subscribed S-NSSAI may serve. -/
def failuresOf {a : String} (x : NssfSent a) : List NssfFailure := nssfFailures.filter fun f => x.opIn f.ops && (x.is f.reason || (f.reason == .noSliceFound && x.is .snssaiNotSupported && x.isNot .defaultAvailable))
/-- It answers a request that fails for a reason of the table, and does not send its client elsewhere. -/
def failsForAReason {a : String} (x : NssfSent a) : Bool := !x.isRequest && x.byNf && !(failuresOf x).isEmpty && !(300 ≤ x.status && x.status < 400)

/-- A request that fails for a reason of the tables is answered with the status code of the reason (`nssfFailures`). 403: no slice instance, mapping or slice information is found; the consumer is not authorized; an S-NSSAI or a tracking area that it gives is not supported in the PLMN. 404: there is no availability information for the NF; the subscription is not found; the consumer does not know the callback URI. 501: none of the events is supported. 400: the consumer has no context for the notification. For several reasons, the code of one of them. -/
abbrev reasonHasItsCode : Rule (NssfSent "code of a failure") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.1.7.3"⟩,
    ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.3.2.3.3"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.3.1"⟩, ⟨"29.531", "6.2.3.4.3.2"⟩, ⟨"29.531", "6.2.5.2.3.1"⟩,
    ⟨"29.531", "6.2.7.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := failsForAReason x = true
  demands x := x.status ∈ (failuresOf x).map (·.status)
  respected := { sent := nssfAnswer (nssfAsk .deleteSubscription) 404 "", told := [(.subscriptionUnknown, true)] }
  broken := { sent := nssfAnswer (nssfAsk .deleteSubscription) 400 "", told := [(.subscriptionUnknown, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reasonHasItsCode.watch : Watch reasonHasItsCode where read := nssfMessages "code of a failure"

/-- The rows of the failure whose status code is the one of this answer, and whose cause has to be given, or may be. -/
def causesFor {a : String} (x : NssfSent a) (due : Bool) : List String := ((failuresOf x).filter fun f => f.causeDue == due && f.cause != "" && f.status == x.status).map (·.cause)

/-- An answer 403 of the NSSF to a request for slice information, or to a PUT or a PATCH of availability information, gives as `cause` SNSSAI_NOT_SUPPORTED if no slice is found or if the S-NSSAI or tracking area is not supported in the PLMN, and NOT_AUTHORIZED if the consumer is not authorized. -/
abbrev causeOfARefusalIsGiven : Rule (NssfSent "cause of a refusal") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.1.7.3"⟩,
    ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.7.3"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.isRequest = false ∧ x.byNssf = true ∧ causesFor x true ≠ []
  demands x := ∃ c ∈ causesFor x true, textAt x.json "cause" = some c
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 403 "{\"cause\":\"SNSSAI_NOT_SUPPORTED\"}", told := [(.noSliceFound, true)] }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 403 "{\"cause\":\"SNSSAI_NOT_SUPPORTED\"}", told := [(.notAuthorized, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeOfARefusalIsGiven.watch : Watch causeOfARefusalIsGiven where read := nssfMessages "cause of a refusal"

/-- For the other reasons, the answer may give the application error as `cause`: NOT_AUTHORIZED to the creation of a subscription; RESOURCE_NOT_FOUND to a PATCH or a DELETE of availability information that is not there; SUBSCRIPTION_NOT_FOUND to the modification of a subscription; UNSUPPORTED_EVENT_TYPE to a subscription without any supported event; RESOURCE_CONTEXT_NOT_FOUND and RESOURCE_URI_STRUCTURE_NOT_FOUND to a notification. -/
abbrev causeOfAFailureMayBeGiven : Rule (NssfSent "cause of another failure") where
  sources := [⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.3.2.3.3"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.3.2"⟩, ⟨"29.531", "6.2.5.2.3.1"⟩, ⟨"29.531", "6.2.7.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NSSF"]
  applies x := x.isRequest = false ∧ x.byNf = true ∧ causesFor x false ≠ []
  demands x := ∃ c ∈ causesFor x false, textAt x.json "cause" = some c
  respected := { sent := nssfAnswer (nssfAsk .patchSubscription "[]") 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}", told := [(.subscriptionUnknown, true)] }
  broken := { sent := nssfAnswer (nssfAsk .patchSubscription "[]") 404 "", told := [(.subscriptionUnknown, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeOfAFailureMayBeGiven.watch : Watch causeOfAFailureMayBeGiven where read := nssfMessages "cause of another failure"

/-- The rows of the application error that an answer gives, for its operation. A deleted subscription has none; the error is then one of 29.500. -/
def rowsOfCause {a : String} (x : NssfSent a) : List NssfFailure := nssfFailures.filter fun f => x.opIn f.ops && f.cause != "" && textAt x.json "cause" == some f.cause
/-- The reason is known not to hold. For slice information, SNSSAI_NOT_SUPPORTED stands for S-NSSAIs that are not supported and for slices that are not found. -/
def reasonMissing {a : String} (x : NssfSent a) (f : NssfFailure) : Bool := x.isNot f.reason && (f.reason != .noSliceFound || x.isNot .snssaiNotSupported)

/-- An answer with an application error of the NSSF services has the status code of this error, 403, 404, 501 or 400 (`nssfFailures`), and gives it only when its reason holds. -/
abbrev applicationErrorMeansWhatItSays : Rule (NssfSent "application error of an answer") where
  sources := [⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.1.7.3"⟩, ⟨"29.531", "6.2.7.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.isRequest = false ∧ x.byNf = true ∧ x.succeeds = false ∧ rowsOfCause x ≠ []
  demands x := ∃ f ∈ rowsOfCause x, x.status = f.status ∧ reasonMissing x f = false
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 403 "{\"cause\":\"NOT_AUTHORIZED\"}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 404 "{\"cause\":\"NOT_AUTHORIZED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationErrorMeansWhatItSays.watch : Watch applicationErrorMeansWhatItSays where read := nssfMessages "application error of an answer"

/-- An answer with an error may give as `cause` one of the errors that all services share, those of Table 5.2.7.2-1 of 29.500. -/
abbrev commonErrorsMayBeUsed : Rule (NssfSent "common application errors") where
  sources := [⟨"29.531", "6.1.7.3"⟩, ⟨"29.531", "6.2.7.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NSSF"]
  applies x := x.op.isSome = true ∧ x.isRequest = false ∧ x.byNf = true ∧ x.sent.isError = true
  demands x := ((textAt x.json "cause").bind (causeRow .nf)).isSome = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 400 "{\"cause\":\"INVALID_QUERY_PARAM\"}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 403 "{\"cause\":\"NOT_AUTHORIZED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonErrorsMayBeUsed.watch : Watch commonErrorsMayBeUsed where read := nssfMessages "common application errors"

/-- The codes beside those of success that the table of a method lists. -/
def codesListed (o : NssfOp) : List Nat := [307, 308] ++ match o with
  | .getSliceInformation | .putAvailability => [403]
  | .patchAvailability => [403, 404]
  | .deleteAvailability | .deleteSubscription | .patchSubscription => [404]
  | .subscribeToEvents => [403, 501]
  | .askOptions => [405, 501]
  | .notifyEvents => [400, 404]

/-- A request that is not fulfilled is answered with a code that the table of its method lists (`codesListed`), or with an error code that 29.500 makes mandatory for the method. -/
abbrev failureHasAListedCode : Rule (NssfSent "listed codes") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "5.3.2.3.2"⟩,
    ⟨"29.531", "5.3.2.4.1"⟩, ⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "5.3.2.6.1"⟩, ⟨"29.531", "5.3.2.7.1"⟩, ⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩,
    ⟨"29.531", "6.2.3.2.3.3"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.3.1"⟩, ⟨"29.531", "6.2.3.4.3.2"⟩, ⟨"29.531", "6.2.3.5.3.1"⟩, ⟨"29.531", "6.2.5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.isRequest = false ∧ x.byNf = true ∧ x.op.isSome = true ∧ 300 ≤ x.status
  demands x := ∀ o ∈ x.op, x.status ∈ codesListed o ∨ (400 ≤ x.status ∧ supportOf x.status x.request.method = some .mandatory)
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 403 "" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 409 "" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureHasAListedCode.watch : Watch failureHasAListedCode where read := nssfMessages "listed codes"

/-! ## Redirections -/

/-- The answer of an NF that sends its client elsewhere. -/
def sendsElsewhere {a : String} (x : NssfSent a) : Bool := !x.isRequest && x.op.isSome && x.byNf && (x.status == 307 || x.status == 308)
/-- The Location header gives another URI than the one of the request; when the NSSF redirects, it is one of the same resource. -/
def givesAnotherUri {a : String} (x : NssfSent a) : Bool := (x.header "location").any fun l => (Http.Uri.read l).any fun u =>
  !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && (x.opIn [.notifyEvents] || x.op.any fun o => o.row.hasPath u.path)

/-- A request may be redirected to another service instance of the same NSSF, or to another NSSF of its set, and a notification to another consumer, with 307 or 308. -/
abbrev redirectionMayBeUsed : Rule (NssfSent "use of redirections") where
  sources := [⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.3.2.3.3"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.3.1"⟩, ⟨"29.531", "6.2.3.4.3.2"⟩,
    ⟨"29.531", "6.2.3.5.3.1"⟩, ⟨"29.531", "6.2.5.2.3.1"⟩, ⟨"29.531", "6.1.10"⟩, ⟨"29.531", "6.2.10"⟩]
  strength := .may
  actors := ["NF service consumer", "NSSF"]
  applies x := x.isRequest = false ∧ x.byNf = true ∧ x.op.isSome = true ∧ x.is .redirects = true
  demands x := x.status = 307 ∨ x.status = 308
  respected := { sent := nssfAnswer (nssfAsk .deleteSubscription) 307 "" [("location", "https://nssf2.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")], told := [(.redirects, true)] }
  broken := { sent := nssfAnswer (nssfAsk .deleteSubscription) 404 "", told := [(.redirects, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionMayBeUsed.watch : Watch redirectionMayBeUsed where read := nssfMessages "use of redirections"

/-- An answer 307 or 308 of an NF has a Location header with another URI than the one of the request: for a redirected request to the NSSF, a URI of the same resource at another service instance of the same NSSF or of its set; for a notification, the endpoint of another consumer. A redirection by an SCP or a SEPP is left to 29.500. -/
abbrev redirectionGivesAnotherUri : Rule (NssfSent "URI of a redirected request") where
  sources := [⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.3.2.3.3"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.3.1"⟩, ⟨"29.531", "6.2.3.4.3.2"⟩,
    ⟨"29.531", "6.2.3.5.3.1"⟩, ⟨"29.531", "6.2.5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := sendsElsewhere x = true
  demands x := givesAnotherUri x = true
  respected := { sent := nssfAnswer (nssfAsk .deleteSubscription) 307 "" [("location", "https://nssf2.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] }
  broken := { sent := nssfAnswer (nssfAsk .deleteSubscription) 307 "" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionGivesAnotherUri.watch : Watch redirectionGivesAnotherUri where read := nssfMessages "URI of a redirected request"

/-- When an NSSF of an NSSF set redirects a request to another NSSF of the set with 307 or 308, the header 3gpp-Sbi-Target-Nf-Id gives the identity of this other NSSF. -/
abbrev newNssfIsNamed : Rule (NssfSent "new NSSF of a redirected request") where
  sources := [⟨"29.531", "6.1.10"⟩, ⟨"29.531", "6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := sendsElsewhere x = true ∧ x.byNssf = true ∧ x.is .toAnotherOfTheSet = true
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome = true
  respected := { sent := nssfAnswer (nssfAsk .deleteSubscription) 307 "" [("location", "https://nssf2.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7"), ("3gpp-sbi-target-nf-id", "nfinst=5a1b2c3d-1111-4bc1-b9da-47c9c5d14b03")], told := [(.toAnotherOfTheSet, true)] }
  broken := { sent := nssfAnswer (nssfAsk .deleteSubscription) 307 "" [("location", "https://nssf2.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")], told := [(.toAnotherOfTheSet, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNssfIsNamed.watch : Watch newNssfIsNamed where read := nssfMessages "new NSSF of a redirected request"

/-- Any other answer 307 or 308 may have the header 3gpp-Sbi-Target-Nf-Id, with the NF instance or the service instance to which the request is redirected. -/
abbrev newTargetMayBeNamed : Rule (NssfSent "new target of a redirected request") where
  sources := [⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.3.2.3.3"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.3.1"⟩, ⟨"29.531", "6.2.3.4.3.2"⟩,
    ⟨"29.531", "6.2.3.5.3.1"⟩, ⟨"29.531", "6.2.5.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NSSF"]
  applies x := sendsElsewhere x = true ∧ x.is .toAnotherOfTheSet = false
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome = true
  respected := { sent := nssfAnswer (nssfAsk .deleteSubscription) 307 "" [("location", "https://nssf2.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7"), ("3gpp-sbi-target-nf-id", "nfinst=5a1b2c3d-1111-4bc1-b9da-47c9c5d14b03")] }
  broken := { sent := nssfAnswer (nssfAsk .deleteSubscription) 307 "" [("location", "https://nssf2.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newTargetMayBeNamed.watch : Watch newTargetMayBeNamed where read := nssfMessages "new target of a redirected request"

/-- An SCP may answer a request of the NSSF services with 307 or 308 and a RedirectResponse of its own, which leads to another SCP; for a request for slice information, a SEPP may do so too. -/
abbrev relayMayInsertTheRedirection : Rule (NssfSent "redirection by a relay") where
  sources := [⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.3.2.3.3"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.3.1"⟩, ⟨"29.531", "6.2.3.4.3.2"⟩,
    ⟨"29.531", "6.2.3.5.3.1"⟩, ⟨"29.531", "6.2.5.2.3.1"⟩]
  strength := .may
  actors := ["SCP", "SEPP"]
  applies x := x.isRequest = false ∧ x.op.isSome = true ∧ x.sent.originates = true ∧ x.is .redirects = true ∧ (x.sent.sender.kind = .scp ∨ x.sent.sender.kind = .sepp ∧ x.opIn [.getSliceInformation] = true)
  demands x := (x.status = 307 ∨ x.status = 308) ∧ (x.json.has "targetScp" = true ∨ x.json.has "targetSepp" = true)
  respected := { sent := nssfAnswer (nssfAsk .askOptions) 307 "{\"cause\":\"SCP_REDIRECTION\",\"targetScp\":\"https://scp2.example.com\"}" [("location", "https://scp2.example.com/")] (sender := Nrf.nrfScp), told := [(.redirects, true)] }
  broken := { sent := nssfAnswer (nssfAsk .askOptions) 504 (sender := Nrf.nrfScp), told := [(.redirects, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayMayInsertTheRedirection.watch : Watch relayMayInsertTheRedirection where read := nssfMessages "redirection by a relay"

/-! ## Headers and media types -/

/-- The answer 200 to an OPTIONS request has an Accept-Encoding header. -/
abbrev optionsTellTheEncodings : Rule (NssfSent "answer to OPTIONS") where
  sources := [⟨"29.531", "5.3.2.7.1"⟩, ⟨"29.531", "6.2.3.5.3.1"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.answersTo [.askOptions] = true ∧ x.byNssf = true ∧ x.status = 200
  demands x := (x.header "accept-encoding").isSome = true
  respected := { sent := nssfAnswer (nssfAsk .askOptions) 200 "" [("accept-encoding", "gzip")] }
  broken := { sent := nssfAnswer (nssfAsk .askOptions) 200 "" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsTellTheEncodings.watch : Watch optionsTellTheEncodings where read := nssfMessages "answer to OPTIONS"

/-- A PUT of availability information may have a Content-Encoding header. -/
abbrev contentEncodingMayBeUsed : Rule (NssfSent "encoding of a PUT") where
  sources := [⟨"29.531", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.putAvailability] = true
  demands x := (x.header "content-encoding").isSome = true
  respected := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" none [("content-encoding", "gzip")] }
  broken := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contentEncodingMayBeUsed.watch : Watch contentEncodingMayBeUsed where read := nssfMessages "encoding of a PUT"

/-- The answer 200 to a PUT of availability information may have an Accept-Encoding header. -/
abbrev putAnswerMayTellTheEncodings : Rule (NssfSent "encodings after a PUT") where
  sources := [⟨"29.531", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NSSF"]
  applies x := x.answersTo [.putAvailability] = true ∧ x.byNssf = true ∧ x.status = 200
  demands x := (x.header "accept-encoding").isSome = true
  respected := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 200 "{\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" [("accept-encoding", "gzip")] }
  broken := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 200 "{\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def putAnswerMayTellTheEncodings.watch : Watch putAnswerMayTellTheEncodings where read := nssfMessages "encodings after a PUT"

/-- The media type of the body of a message: JSON Patch for a PATCH, Problem Details for an error, JSON otherwise. -/
def mediaTypeDue {a : String} (x : NssfSent a) : String := if x.isRequest then (if x.opIn [.patchAvailability, .patchSubscription] then "application/json-patch+json" else "application/json") else if x.sent.isError then "application/problem+json" else "application/json"
/-- The media type of a Content-Type header, without its parameters. -/
def mediaTypeOf (v : String) : String := String.ofList (Http.lower ((v.toList.takeWhile (· != ';')).filter (· != ' ')))

/-- A body in the messages of the NSSF services has the Content-Type "application/json"; that of a PATCH request has "application/json-patch+json", and the problem details of an error have "application/problem+json". -/
abbrev bodiesHaveTheirMediaType : Rule (NssfSent "media type of a body") where
  sources := [⟨"29.531", "6.1.2.2.2"⟩, ⟨"29.531", "6.2.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.op.isSome = true ∧ x.byNf = true ∧ x.sent.body ≠ []
  demands x := (x.header "content-type").map mediaTypeOf = some (mediaTypeDue x)
  respected := { sent := nssfAsk .patchSubscription "[]" }
  broken := { sent := { nssfAsk .patchSubscription "[]" with request := { nssfRequest .patchSubscription with headers := [("content-type", "application/json")], body := ascii "[]" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodiesHaveTheirMediaType.watch : Watch bodiesHaveTheirMediaType where read := nssfMessages "media type of a body"

/-- The content types of each API, as `supportsContentType` names them. -/
def nssfContentTypes : List String := ["nnssf-nsselection application/json", "nnssf-nsselection application/problem+json", "nnssf-nssaiavailability application/json", "nnssf-nssaiavailability application/problem+json", "nnssf-nssaiavailability application/json-patch+json"]

/-- The nodes of an API of the NSSF support its content types (`nssfContentTypes`): JSON and Problem Details for both APIs, and JSON Patch for NSSAIAvailability. -/
abbrev nssfContentTypesAreSupported : Rule (NssfDecided .supportsContentType) where
  sources := [⟨"29.531", "6.1.2.2.2"⟩, ⟨"29.531", "6.2.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.kind = .nf ∧ x.about ∈ nssfContentTypes
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nnssf-nsselection application/json", done := true }
  broken := { nfType := "NSSF", about := "nnssf-nssaiavailability application/json-patch+json", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssfContentTypesAreSupported.watch : Watch nssfContentTypesAreSupported where read := nssfDecided .supportsContentType

/-- The NSSF supports gzip coding in requests and in responses of the NSSAIAvailability API, and says so in the Accept-Encoding header as 29.500 6.9 describes it. -/
abbrev nssfShouldSupportGzip : Rule (NssfDecided .supportsGzip) where
  sources := [⟨"29.531", "6.2.2.2.3"⟩]
  strength := .should
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.about ∈ ["requests", "responses", "indication in Accept-Encoding"]
  demands x := x.done = true
  respected := { nfType := "NSSF", about := "requests", done := true }
  broken := { nfType := "NSSF", about := "indication in Accept-Encoding", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssfShouldSupportGzip.watch : Watch nssfShouldSupportGzip where read := nssfDecided .supportsGzip

/-! ## What the APIs leave to other clauses -/

/-- The clauses to which the APIs send, as `followsClause` names them: structure of the URIs (29.501 4.4.1), HTTP/2 (29.500 5), standard headers (29.500 5.2.2), JSON (29.500 5.4), error handling (29.500 5.2.4) and protocol errors (29.500 5.2.7.2), negotiation of features (29.500 6.6), the communication options (29.500 6.9), the syntax of the features (29.571 5.2.2), and the OpenAPI files (29.531 A). -/
def nssfCommonClauses : List String := ["29.501 4.4.1", "29.500 5", "29.500 5.2.2", "29.500 5.4", "29.500 5.2.4", "29.500 5.2.7.2", "29.500 6.6", "29.500 6.9", "29.571 5.2.2", "29.531 A"]

/-- The nodes of both APIs of the NSSF follow the clauses to which these send (`nssfCommonClauses`): the structure of URIs, HTTP/2, the standard headers, JSON, the handling of errors and of protocol errors, the negotiation of features and their syntax, the discovery of communication options, and the OpenAPI files of annex A. -/
abbrev commonHttpClausesAreFollowed : Rule (NssfDecided .followsClause) where
  sources := [⟨"29.531", "6.1.1"⟩, ⟨"29.531", "6.1.2.1"⟩, ⟨"29.531", "6.1.2.2.1"⟩, ⟨"29.531", "6.1.2.2.2"⟩, ⟨"29.531", "6.1.7.1"⟩, ⟨"29.531", "6.1.7.2"⟩, ⟨"29.531", "6.1.8"⟩, ⟨"29.531", "6.2.1"⟩,
    ⟨"29.531", "6.2.2.1"⟩, ⟨"29.531", "6.2.2.2.1"⟩, ⟨"29.531", "6.2.2.2.2"⟩, ⟨"29.531", "6.2.3.5.3.1"⟩, ⟨"29.531", "6.2.7.1"⟩, ⟨"29.531", "6.2.7.2"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.kind = .nf ∧ x.about ∈ nssfCommonClauses
  demands x := x.done = true
  respected := { nfType := "AMF", about := "29.500 5", done := true }
  broken := { nfType := "NSSF", about := "29.500 6.6", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonHttpClausesAreFollowed.watch : Watch commonHttpClausesAreFollowed where read := nssfDecided .followsClause

/-- If OAuth 2.0 is used, a consumer obtains an access token from the NRF, with the Access Token Request service of 29.510, before it uses an API of the NSSF. -/
abbrev tokenIsObtainedFirst : Rule (NssfDecided .obtainsTokenFirst) where
  sources := [⟨"29.531", "6.1.9"⟩, ⟨"29.531", "6.2.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.about ∈ ["nnssf-nsselection", "nnssf-nssaiavailability"] ∧ x.is .oauthUsed = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nnssf-nsselection", told := [(.oauthUsed, true)], done := true }
  broken := { nfType := "AMF", about := "nnssf-nssaiavailability", told := [(.oauthUsed, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenIsObtainedFirst.watch : Watch tokenIsObtainedFirst where read := nssfDecided .obtainsTokenFirst

/-! ## Features -/

/-- The place of `supportedFeatures` in the messages that have it: a query parameter in the request for slice information, an attribute of the body in the others. -/
def featuresDue {a : String} (x : NssfSent a) : Bool := x.asksFor [.getSliceInformation, .putAvailability, .subscribeToEvents] || (x.byNssf && x.answersTo [.getSliceInformation, .putAvailability, .patchAvailability, .subscribeToEvents, .patchSubscription] && (x.status == 200 || x.status == 201))
def tellsFeatures {a : String} (x : NssfSent a) : Bool := if x.asksFor [.getSliceInformation] then x.query.has "supported-features" else x.json.has "supportedFeatures"

/-- A node that supports at least one feature of the API tells its supported features: a consumer in the query parameter `supported-features` of a request for slice information, and in `supportedFeatures` in the body of a PUT of availability information and of the creation of a subscription; the NSSF in `supportedFeatures` in the slice information, the authorized availability information and the subscription data that it returns. -/
abbrev nssfFeaturesAreTold : Rule (NssfSent "features told") where
  sources := [⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.8"⟩, ⟨"29.531", "6.2.6.2.2"⟩, ⟨"29.531", "6.2.6.2.6"⟩, ⟨"29.531", "6.2.6.2.8"⟩, ⟨"29.531", "6.2.6.2.9"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := featuresDue x = true ∧ x.is .supportsSomeFeature = true
  demands x := tellsFeatures x = true
  respected := { sent := sliceAsk [("supported-features", "1")], told := [(.supportsSomeFeature, true)] }
  broken := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 200 "{\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}", told := [(.supportsSomeFeature, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssfFeaturesAreTold.watch : Watch nssfFeaturesAreTold where read := nssfMessages "features told"

def optionalNssfFeatures : List String := ["nnssf-nsselection TargetNssai", "nnssf-nsselection RSIPCE", "nnssf-nsselection SIOP", "nnssf-nssaiavailability ONSSAI", "nnssf-nssaiavailability SUMOD", "nnssf-nssaiavailability EANAN",
  "nnssf-nssaiavailability SATAS", "nnssf-nssaiavailability NSIUN", "nnssf-nssaiavailability NSRP"]
def redirectionFeatures : List String := ["nnssf-nsselection ES3XX", "nnssf-nssaiavailability ES3XX"]
/-- What a feature consists of is for this node: for EANAN and SATAS, the NSSF, and for EANAN the consumer too, which accepts an empty array and deletes its data; for ES3XX and NSRP, the consumer; for ONSSAI, SUMOD and the others, both. -/
def featureConcerns (x : NssfDecided .actsOnFeature) : Bool :=
  if (redirectionFeatures ++ ["nnssf-nssaiavailability NSRP"]).contains x.about then !x.byNssf else if x.about == "nnssf-nssaiavailability SATAS" then x.byNssf else optionalNssfFeatures.contains x.about

/-- The nodes of both APIs support the mandatory feature ES3XX, the extended handling of redirections. -/
abbrev extendedRedirectionIsSupported : Rule (NssfDecided .supportsFeature) where
  sources := [⟨"29.531", "6.1.8"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.kind = .nf ∧ x.about ∈ redirectionFeatures
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nnssf-nsselection ES3XX", done := true }
  broken := { nfType := "AMF", about := "nnssf-nssaiavailability ES3XX", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedRedirectionIsSupported.watch : Watch extendedRedirectionIsSupported where read := nssfDecided .supportsFeature

/-- A node may support each of the other features (`optionalNssfFeatures`): TargetNssai, RSIPCE and SIOP of NSSelection; ONSSAI, SUMOD, EANAN, SATAS, NSIUN and NSRP of NSSAIAvailability. -/
abbrev otherNssfFeaturesAreOptional : Rule (NssfDecided .supportsFeature) where
  sources := [⟨"29.531", "6.1.8"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .may
  actors := ["NF service consumer", "NSSF"]
  applies x := x.kind = .nf ∧ x.about ∈ optionalNssfFeatures
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nnssf-nsselection SIOP", done := true }
  broken := { nfType := "AMF", about := "nnssf-nssaiavailability NSRP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherNssfFeaturesAreOptional.watch : Watch otherNssfFeaturesAreOptional where read := nssfDecided .supportsFeature

/-- A node that supports a feature supports what the feature consists of (`featureConcerns`). A consumer, ES3XX: it handles 307 and 308 for every operation of the service; NSRP: it replaces slices as 23.501 says; EANAN: it accepts an empty array of authorized data and deletes what it stored. The NSSF, EANAN: it notifies with an empty array when nothing is authorized; SATAS: it lets a consumer subscribe to all the tracking areas of an AMF set. Both, TargetNssai: the Target NSSAI as 23.501 says; RSIPCE: slice information for PDN connections; SIOP: slice information for other purposes, such as the load analytics of an NWDAF; ONSSAI: data for lists and ranges of tracking areas and for several home PLMNs; SUMOD: modification of subscriptions; NSIUN: notifications of unavailable slice instances. -/
abbrev supportedFeatureIsCarriedOut : Rule (NssfDecided .actsOnFeature) where
  sources := [⟨"29.531", "6.1.8"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.kind = .nf ∧ featureConcerns x = true ∧ x.is .featureSupported = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nnssf-nsselection ES3XX", told := [(.featureSupported, true)], done := true }
  broken := { nfType := "NSSF", about := "nnssf-nssaiavailability SATAS", told := [(.featureSupported, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportedFeatureIsCarriedOut.watch : Watch supportedFeatureIsCarriedOut where read := nssfDecided .actsOnFeature

/-- A consumer that does not support ES3XX handles redirections as in Release 15 only, not with the extended handling. -/
abbrev withoutTheFeatureOldRedirection : Rule (NssfDecided .actsOnFeature) where
  sources := [⟨"29.531", "6.1.8"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byNssf = false ∧ x.about ∈ redirectionFeatures ∧ x.isNot .featureSupported = true
  demands x := x.done = false
  respected := { nfType := "AMF", about := "nnssf-nsselection ES3XX", told := [(.featureSupported, false)], done := false }
  broken := { nfType := "AMF", about := "nnssf-nsselection ES3XX", told := [(.featureSupported, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def withoutTheFeatureOldRedirection.watch : Watch withoutTheFeatureOldRedirection where read := nssfDecided .actsOnFeature

/-- The attributes and parameters that belong to a feature, in the message: the feature, and whether one of them is there. -/
def featureUses {a : String} (x : NssfSent a) : List (String × Bool) :=
  let j := x.json; let entries := availabilityEntries x
  if x.opIn [.getSliceInformation] then
    if x.isRequest then [("RSIPCE", x.query.has "slice-info-request-for-pdn-connection"), ("SIOP", x.query.has "slice-info-request-for-other-purpose"), ("TargetNssai", (updateInfo x).has "rejectedNssaiRa")]
    else [("RSIPCE", j.has "mappingOfNssai"), ("SIOP", j.has "snssaiInfoRspData"), ("TargetNssai", j.has "targetNssai")]
  else [("ONSSAI", j.has "taiRangeList" || entries.any (fun e => e.has "taiList" || e.has "taiRangeList") || (objectsIn 16 j).any fun o => o.has "homePlmnIdList" || o.has "roamingRestriction"),
    ("SATAS", j.has "allAmfSetTaiInd"), ("NSRP", x.opIn [.notifyEvents] && j.has "altNssai"), ("NSIUN", x.opIn [.notifyEvents] && j.has "unavailableNsiList"), ("SUMOD", x.asksFor [.patchSubscription])]

/-- A node does not use what belongs to a feature that it knows the other side not to support (`featureUses`). RSIPCE: the parameter for PDN connections and `mappingOfNssai`; SIOP: the parameter for other purposes and `snssaiInfoRspData`; TargetNssai: `rejectedNssaiRa` and `targetNssai`; ONSSAI: lists and ranges of tracking areas in availability data, ranges in a subscription, `homePlmnIdList` and `roamingRestriction`; SATAS: `allAmfSetTaiInd`; NSRP: `altNssai`; NSIUN: `unavailableNsiList`; SUMOD: the PATCH of a subscription. -/
abbrev attributesNeedTheirFeature : Rule (NssfSent "attributes of a feature") where
  sources := [⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "5.3.2.3.2"⟩, ⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.13"⟩, ⟨"29.531", "6.2.6.2.3"⟩,
    ⟨"29.531", "6.2.6.2.4"⟩, ⟨"29.531", "6.2.6.2.5"⟩, ⟨"29.531", "6.2.6.2.8"⟩, ⟨"29.531", "6.2.6.2.10"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.byNf = true ∧ x.op.isSome = true ∧ x.known "feature that the peer lacks" ≠ []
  demands x := ∀ p ∈ featureUses x, p.1 ∈ x.known "feature that the peer lacks" → p.2 = false
  respected := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")] [.known "feature that the peer lacks" "SIOP"] }
  broken := { sent := nssfAsk .patchSubscription "[]" (facts := [.known "feature that the peer lacks" "SUMOD"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesNeedTheirFeature.watch : Watch attributesNeedTheirFeature where read := nssfMessages "attributes of a feature"

end FiveG.Nssf
