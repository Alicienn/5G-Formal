import FiveG.Nrf.Node

/-! What a consumer sends to the NRF: the method, the URI, the query and the body of each request (29.510 5.2.2, 5.3.2, 5.4.2, 5.5.2). -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Method, URI and content -/

/-- Each operation of the NRF is asked for with its own method on its own resource (`nrfRows`): a profile is registered or replaced with PUT, changed or confirmed with PATCH and removed with DELETE on the URI of the NF instance; shared data likewise on theirs; a subscription is created with POST on the collection, prolonged with PATCH and removed with DELETE on its own URI; lists, single profiles, shared data, discovery results, routing information and bootstrapping information are read with GET; tokens and keys are asked for with POST. The paths of the NFManagement and NFDiscovery services have their API names, `nnrf-nfm` and `nnrf-disc`; the endpoints for tokens, keys and bootstrapping stand directly after scheme and authority. A notification is a POST request. -/
abbrev requestHasItsMethodAndPath : Rule (NrfSent "method and path") where
  sources := [⟨"29.510", "5.1"⟩, ⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "5.2.2.3.1A"⟩, ⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "5.2.2.4.2"⟩, ⟨"29.510", "5.2.2.4.3"⟩, ⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.2.2.5.3"⟩, ⟨"29.510", "5.2.2.5.6"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.6.2"⟩, ⟨"29.510", "5.2.2.6.3"⟩, ⟨"29.510", "5.2.2.7.2"⟩, ⟨"29.510", "5.2.2.7.3"⟩, ⟨"29.510", "5.2.2.8.1"⟩, ⟨"29.510", "5.2.2.9.1"⟩, ⟨"29.510", "5.2.2.10"⟩, ⟨"29.510", "5.2.2.11"⟩, ⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.3"⟩, ⟨"29.510", "5.3.2.2.6"⟩, ⟨"29.510", "5.3.2.3"⟩, ⟨"29.510", "5.3.2.4"⟩, ⟨"29.510", "5.3.2.5"⟩, ⟨"29.510", "5.3.2.6"⟩, ⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "5.4.2.3.1"⟩, ⟨"29.510", "5.5.2.2.1"⟩, ⟨"29.510", "6.1.3.1"⟩, ⟨"29.510", "6.1.3.2.2"⟩, ⟨"29.510", "6.1.3.3.2"⟩, ⟨"29.510", "6.1.3.4.2"⟩, ⟨"29.510", "6.1.3.5.2"⟩, ⟨"29.510", "6.1.3.6.2"⟩, ⟨"29.510", "6.1.3.7.2"⟩, ⟨"29.510", "6.1.3.2.3.1"⟩, ⟨"29.510", "6.1.3.2.3.2"⟩, ⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.3.3.2"⟩, ⟨"29.510", "6.1.3.3.3.3"⟩, ⟨"29.510", "6.1.3.3.3.4"⟩, ⟨"29.510", "6.1.3.4.3.1"⟩, ⟨"29.510", "6.1.3.5.3.1"⟩, ⟨"29.510", "6.1.3.5.3.2"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩, ⟨"29.510", "6.1.3.6.3.3"⟩, ⟨"29.510", "6.1.3.6.3.4"⟩, ⟨"29.510", "6.1.3.7.3.1"⟩, ⟨"29.510", "6.1.5.2.2"⟩, ⟨"29.510", "6.3.2"⟩, ⟨"29.510", "6.3.4.1"⟩, ⟨"29.510", "6.3.4.2.2"⟩, ⟨"29.510", "6.3.4.3.2"⟩, ⟨"29.510", "6.4.1"⟩, ⟨"29.510", "6.4.3.1"⟩, ⟨"29.510", "6.4.3.2.2"⟩, ⟨"29.510", "6.4.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.isRequest = true ∧ x.intent ≠ none
  demands x := ∀ o ∈ x.intent, x.request.method = o.row.method ∧ (o.row.path ≠ [] → o.row.hasPath x.request.path = true)
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm", intent := some .getToken }
  broken := { sent := nrfAsk .subscribe "{}", intent := some .discover }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHasItsMethodAndPath.watch : Watch requestHasItsMethodAndPath where read := nrfMessages "method and path"

/-- The parameters of a body in the form of a query, percent-decoded. -/
def formOf (body : List UInt8) : List (String × String) := (Http.pieces '&' (textOf body).toList []).map fun p => (percentDecode (String.ofList (p.toList.takeWhile (· != '='))), percentDecode (String.ofList ((p.toList.dropWhile (· != '=')).drop 1)))
/-- The content that a request for this operation has to have. -/
def requestContent {a : String} (x : NrfSent a) : NrfOp → Bool
  | .putProfile => x.json.isObject && (x.json.values "nfInstanceId").all fun i => (i.string?).any (sameText · x.resource)
  | .putSharedData => x.json.isObject
  | .updateProfile | .updateSharedData => isPatch x.json
  | .heartBeat => isPatch x.json && (patchItems x.json).any fun (o, p, v) => o == "replace" && p == "/nfStatus" && Json.isOneOf ["REGISTERED", "UNDISCOVERABLE"] v
  | .updateSubscription => isPatch x.json && (patchItems x.json).all fun (o, p, v) => o == "replace" && p == "/validityTime" && v.isDateTime
  | .subscribe => x.json.one "nfStatusNotificationUri" Json.isString
  | .subscribeRoutingInfo => x.json.one "callbackUri" Json.isString
  | .discover => !x.query.isEmpty
  | .retrieveSharedDataList => x.sent.body.isEmpty && x.query.any fun (n, v) => ["shared-data-ids", "sharedDataIdList"].contains n && v != ""
  | .getToken => let f := formOf x.sent.body; f.contains ("grant_type", "client_credentials") && f.any (fun (n, v) => n == "nfInstanceId" && v != "") && f.any fun (n, v) => n == "scope" && v != ""
  | .retrieveKey => x.json.one "issuer" Json.isString && !(elementsAt x.json "headerParameters").isEmpty
  | .deregister | .deregisterSharedData | .unsubscribe | .unsubscribeRoutingInfo | .listInstances | .checkCapabilities | .retrieveProfile | .retrieveSharedData => x.sent.body.isEmpty
  | .bootstrap => x.sent.body.isEmpty && x.query.isEmpty
  | _ => true

/-- What the body or the query of a request has. Registration or replacement of a profile: the NF instance, with the identity of the URI; of shared data: the shared data. Changes of a profile or of shared data: a list of operations, each to add, to remove or to replace. A heart-beat: the replacement of `nfStatus` by REGISTERED or UNDISCOVERABLE. The update of a subscription: a new `validityTime`, and no other change. Subscriptions: the callback URI. Discovery: the criteria, as query parameters. A list of shared data: the identities, in the query. A token: the grant type of client credentials, the NF instance and the scope. A key: the issuer of the token and the header parameters that identify the key. Removals: an empty body. The GET of the list, of a profile, of shared data or of a set of shared data, the OPTIONS request and the removals have no body; the bootstrapping request has neither body nor query. -/
abbrev requestHasItsContent : Rule (NrfSent "content of a request") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "5.2.2.3.1A"⟩, ⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "5.2.2.4.2"⟩, ⟨"29.510", "5.2.2.4.3"⟩, ⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.2.2.5.3"⟩, ⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.2.2.5.6"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.7.2"⟩, ⟨"29.510", "5.2.2.7.3"⟩, ⟨"29.510", "5.2.2.11"⟩, ⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.4"⟩, ⟨"29.510", "5.3.2.6"⟩, ⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩, ⟨"29.510", "5.4.2.3.1"⟩, ⟨"29.510", "6.1.3.2.3.1"⟩, ⟨"29.510", "6.1.3.2.3.2"⟩, ⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.3.3.2"⟩, ⟨"29.510", "6.1.3.3.3.3"⟩, ⟨"29.510", "6.1.3.3.3.4"⟩, ⟨"29.510", "6.1.3.4.3.1"⟩, ⟨"29.510", "6.1.3.5.3.1"⟩, ⟨"29.510", "6.1.3.5.3.2"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩, ⟨"29.510", "6.1.3.6.3.3"⟩, ⟨"29.510", "6.1.3.6.3.4"⟩, ⟨"29.510", "6.1.3.7.3.1"⟩, ⟨"29.510", "6.1.5.2.2"⟩, ⟨"29.510", "6.3.4.2.2"⟩, ⟨"29.510", "6.3.4.3.2"⟩, ⟨"29.510", "6.3.5.2.2"⟩, ⟨"29.510", "6.3.5.2.7"⟩, ⟨"29.510", "6.4.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.isRequest = true ∧ x.op ≠ none
  demands x := ∀ o ∈ x.op, requestContent x o = true
  respected := { sent := nrfAsk .heartBeat "[{\"op\":\"replace\",\"path\":\"/nfStatus\",\"value\":\"REGISTERED\"},{\"op\":\"replace\",\"path\":\"/load\",\"value\":50}]" }
  broken := { sent := nrfAsk .updateSubscription "[{\"op\":\"replace\",\"path\":\"/validityTime\",\"value\":\"2026-12-30T23:20:50Z\"},{\"op\":\"replace\",\"path\":\"/nfStatusNotificationUri\",\"value\":\"https://amf1.example.com/n\"}]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHasItsContent.watch : Watch requestHasItsContent where read := nrfMessages "content of a request"

/-! ## Identities -/

/-- A UUID of version 4: the version digit is 4, and the variant digit 8, 9, a or b. -/
def isUuid4 (s : String) : Bool := uuid.accepts s && (s.toList[14]? == some '4') && match s.toList[19]? with | some c => ['8', '9', 'a', 'b', 'A', 'B'].contains c | none => false
/-- The UUIDs in the request URI, in the Location header and in the body of a message. -/
def uuidsIn {a : String} (x : NrfSent a) : List String :=
  ((if x.isRequest then x.request.path else []) ++ (match x.header "location" with | some l => Http.pieces '/' l.toList [] | none => []) ++ (textsIn 32 x.json).flatMap fun t => Http.pieces '/' t.toList []).filter uuid.accepts

/-- The identity that a consumer gives to its NF instance, or to shared data, in the URI of the registration is a UUID of version 4. -/
abbrev identifiersAreUuids : Rule (NrfSent "identity of a new resource") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "6.1.3.6.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NRF"]
  applies x := x.asksFor [.putProfile, .putSharedData] = true
  demands x := isUuid4 x.resource = true
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" }
  broken := { sent := nrfAsk .putProfile "{}" (id := "4947a69a-f61b-11ef-b9da-47c9c5d14b64") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiersAreUuids.watch : Watch identifiersAreUuids where read := nrfMessages "identity of a new resource"

/-- At a registration, the UUIDs in the URIs and in the contents of request and response are written with hexadecimal digits in lower case. -/
abbrev identifiersAreInLowerCase : Rule (NrfSent "case of the identities") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "6.1.3.6.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NRF"]
  applies x := x.opIn [.putProfile, .putSharedData] = true ∧ uuidsIn x ≠ []
  demands x := ∀ u ∈ uuidsIn x, u.toList = Http.lower u.toList
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" }
  broken := { sent := nrfAsk .putProfile "{}" (id := "4947A69A-f61b-4bc1-b9da-47c9c5d14b64") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiersAreInLowerCase.watch : Watch identifiersAreInLowerCase where read := nrfMessages "case of the identities"

/-! ## Registration -/

/-- An NF instance whose NF type is a custom one may give data of its own in the attribute `customInfo` when it registers. -/
abbrev customInfoMayBeGiven : Rule (NrfSent "data of a custom NF") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.putProfile] = true ∧ x.is .customNfType = true
  demands x := x.json.has "customInfo" = true
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"customInfo\":{\"colour\":3}}", told := [(.customNfType, true)] }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}", told := [(.customNfType, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def customInfoMayBeGiven.watch : Watch customInfoMayBeGiven where read := nrfMessages "data of a custom NF"

/-- Whether the body refers to shared data, for the whole profile or for a service. -/
def refersToSharedData (j : Json) : Bool := (namesIn j).any ["sharedProfileDataId", "sharedServiceDataId"].contains || (patchItems j).any fun (o, p, _) => o != "remove" && ["sharedProfileDataId", "sharedServiceDataId"].contains (lastSegment p)

/-- With the feature "Shared-Data-Registration", a profile that is registered or updated may have the identities of shared data in place of the data themselves. -/
abbrev profileMayReferToSharedData : Rule (NrfSent "use of shared data") where
  sources := [⟨"29.510", "5.2.1"⟩, ⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "6.1.9"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP", "SEPP"]
  applies x := x.asksFor [.putProfile, .updateProfile] = true ∧ x.is .sharedRegistrationSupported = true
  demands x := refersToSharedData x.json = true
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"sharedProfileDataId\":\"4ace9d34-2c69-4f99-92d5-a73a3fe8e23b\"}", told := [(.sharedRegistrationSupported, true)] }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}", told := [(.sharedRegistrationSupported, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profileMayReferToSharedData.watch : Watch profileMayReferToSharedData where read := nrfMessages "use of shared data"

/-- Without the feature "Shared-Data-Registration", a profile that is registered or updated does not have the identity of shared data. -/
abbrev sharedDataNeedsItsFeature : Rule (NrfSent "shared data without the feature") where
  sources := [⟨"29.510", "5.2.1"⟩, ⟨"29.510", "5.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "SEPP"]
  applies x := x.asksFor [.putProfile, .updateProfile] = true ∧ x.isNot .sharedRegistrationSupported = true
  demands x := refersToSharedData x.json = false
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}", told := [(.sharedRegistrationSupported, false)] }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"sharedProfileDataId\":\"4ace9d34-2c69-4f99-92d5-a73a3fe8e23b\"}", told := [(.sharedRegistrationSupported, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataNeedsItsFeature.watch : Watch sharedDataNeedsItsFeature where read := nrfMessages "shared data without the feature"

/-- The names of the services in a profile. -/
def servicesIn (j : Json) : List String := (elementsAt j "nfServices" ++ elementsAt j "nfServiceList").filterMap (textAt · "serviceName")
/-- An NRF registers its own profile: it does not carry on the registration of another NF. -/
def registersItself {a : String} (x : NrfSent a) : Bool := x.asksFor [.putProfile] && x.byNrf && x.relays.isNone

/-- An NRF that registers in another NRF gives "NRF" as its NF type, and has the services `nnrf-disc` and `nnrf-nfm` in its profile. -/
abbrev nrfRegistersWithItsTypeAndServices : Rule (NrfSent "registration of an NRF") where
  sources := [⟨"29.510", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := registersItself x = true
  demands x := textAt x.json "nfType" = some "NRF" ∧ "nnrf-disc" ∈ servicesIn x.json ∧ "nnrf-nfm" ∈ servicesIn x.json
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b68\",\"nfType\":\"NRF\",\"nfStatus\":\"REGISTERED\",\"nfServices\":[{\"serviceName\":\"nnrf-nfm\"},{\"serviceName\":\"nnrf-disc\"}]}" (id := nrfTwo.instanceId) (sender := nrfTwo) }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b68\",\"nfType\":\"NRF\",\"nfStatus\":\"REGISTERED\",\"nfServices\":[{\"serviceName\":\"nnrf-nfm\"}]}" (id := nrfTwo.instanceId) (sender := nrfTwo) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfRegistersWithItsTypeAndServices.watch : Watch nrfRegistersWithItsTypeAndServices where read := nrfMessages "registration of an NRF"

/-- An NRF that registers in another NRF may also have the service `nnrf-oauth2` in its profile. -/
abbrev nrfMayRegisterItsTokenService : Rule (NrfSent "token service of a registering NRF") where
  sources := [⟨"29.510", "5.2.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := registersItself x = true
  demands x := "nnrf-oauth2" ∈ servicesIn x.json
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b68\",\"nfType\":\"NRF\",\"nfStatus\":\"REGISTERED\",\"nfServices\":[{\"serviceName\":\"nnrf-nfm\"},{\"serviceName\":\"nnrf-disc\"},{\"serviceName\":\"nnrf-oauth2\"}]}" (id := nrfTwo.instanceId) (sender := nrfTwo) }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b68\",\"nfType\":\"NRF\",\"nfStatus\":\"REGISTERED\",\"nfServices\":[{\"serviceName\":\"nnrf-nfm\"},{\"serviceName\":\"nnrf-disc\"}]}" (id := nrfTwo.instanceId) (sender := nrfTwo) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfMayRegisterItsTokenService.watch : Watch nrfMayRegisterItsTokenService where read := nrfMessages "token service of a registering NRF"

/-- An NRF that registers in another NRF may give `nrfInfo`, with what it holds on NFs by configuration or from their registrations: it can serve the discovery of the NFs that this information describes. -/
abbrev nrfMayTellWhomItServes : Rule (NrfSent "information of a registering NRF") where
  sources := [⟨"29.510", "5.2.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := registersItself x = true
  demands x := x.json.has "nrfInfo" = true
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b68\",\"nfType\":\"NRF\",\"nfStatus\":\"REGISTERED\",\"nfServices\":[{\"serviceName\":\"nnrf-nfm\"},{\"serviceName\":\"nnrf-disc\"}],\"nrfInfo\":{\"servedAmfInfo\":{}}}" (id := nrfTwo.instanceId) (sender := nrfTwo) }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b68\",\"nfType\":\"NRF\",\"nfStatus\":\"REGISTERED\",\"nfServices\":[{\"serviceName\":\"nnrf-nfm\"},{\"serviceName\":\"nnrf-disc\"}]}" (id := nrfTwo.instanceId) (sender := nrfTwo) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfMayTellWhomItServes.watch : Watch nrfMayTellWhomItServes where read := nrfMessages "information of a registering NRF"

/-- An SCP and a SEPP are registered as NFs are: their profile has an NF instance ID, and an NF type of its own, "SCP" or "SEPP". -/
abbrev relaysHaveAnNfTypeAndIdentity : Rule (NrfSent "registration of an SCP or SEPP") where
  sources := [⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.3.2.1"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := x.asksFor [.putProfile] = true ∧ (x.sent.sender.kind = .scp ∨ x.sent.sender.kind = .sepp) ∧ x.relays = none
  demands x := textAt x.json "nfType" = some (if x.sent.sender.kind = .scp then "SCP" else "SEPP") ∧ (textAt x.json "nfInstanceId").isSome = true
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SCP\",\"nfStatus\":\"REGISTERED\"}" (sender := nrfScp) }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" (sender := nrfScp) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysHaveAnNfTypeAndIdentity.watch : Watch relaysHaveAnNfTypeAndIdentity where read := nrfMessages "registration of an SCP or SEPP"

/-- The profile of an SCP has no NF services, because an SCP offers none. -/
abbrev scpHasNoServices : Rule (NrfSent "services of an SCP") where
  sources := [⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.3.2.1"⟩, ⟨"29.510", "D"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.asksFor [.putProfile] = true ∧ x.sent.sender.kind = .scp ∧ x.relays = none
  demands x := elementsAt x.json "nfServices" = [] ∧ elementsAt x.json "nfServiceList" = []
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SCP\",\"nfStatus\":\"REGISTERED\"}" (sender := nrfScp) }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SCP\",\"nfStatus\":\"REGISTERED\",\"nfServices\":[{\"serviceName\":\"nscp\"}]}" (sender := nrfScp) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpHasNoServices.watch : Watch scpHasNoServices where read := nrfMessages "services of an SCP"

/-- The profile, or one of its services, is in Canary Release condition: by its status, or by the flag beside the status REGISTERED. -/
def isCanary (j : Json) : Bool :=
  let status := (textAt j "nfStatus").orElse fun _ => textAt j "nfServiceStatus"
  status == some "CANARY_RELEASE" || status == some "REGISTERED" && isTrue j "canaryRelease"
def canariesIn (j : Json) : List Json := (j :: elementsAt j "nfServices" ++ elementsAt j "nfServiceList").filter isCanary

/-- A producer in Canary Release condition registers with this condition, by the status CANARY_RELEASE or by `canaryRelease` set to true beside the status REGISTERED, for the instance or for a service instance, and gives there the conditions under which it is to be selected. -/
abbrev canaryIsRegisteredWithItsConditions : Rule (NrfSent "registration in Canary Release condition") where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.putProfile] = true ∧ x.is .canaryCondition = true
  demands x := canariesIn x.json ≠ [] ∧ ∀ c ∈ canariesIn x.json, c.has "selectionConditions" = true ∨ x.json.has "selectionConditions" = true
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"CANARY_RELEASE\",\"selectionConditions\":{\"supiRangeList\":[{\"start\":\"1234511111\",\"end\":\"1234599999\"}]}}", told := [(.canaryCondition, true)] }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"CANARY_RELEASE\"}", told := [(.canaryCondition, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def canaryIsRegisteredWithItsConditions.watch : Watch canaryIsRegisteredWithItsConditions where read := nrfMessages "registration in Canary Release condition"

/-- The Canary Release condition may be shown with `canaryRelease` set to true while the status stays REGISTERED: consumers that do not know the feature go on selecting the instance. This is so for an NF, a service instance, an SCP and a SEPP. -/
abbrev canaryMayBeAFlagOnly : Rule (NrfSent "Canary Release by the flag") where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP", "SEPP"]
  applies x := x.asksFor [.putProfile] = true ∧ x.is .canaryCondition = true
  demands x := ∃ c ∈ canariesIn x.json, isTrue c "canaryRelease" = true
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"REGISTERED\",\"canaryRelease\":true,\"selectionConditions\":{\"supiRangeList\":[{\"start\":\"1234511111\",\"end\":\"1234599999\"}]}}", told := [(.canaryCondition, true)] }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"CANARY_RELEASE\",\"selectionConditions\":{\"supiRangeList\":[{\"start\":\"1234511111\",\"end\":\"1234599999\"}]}}", told := [(.canaryCondition, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def canaryMayBeAFlagOnly.watch : Watch canaryMayBeAFlagOnly where read := nrfMessages "Canary Release by the flag"

/-- The Canary Release condition may be shown by the status CANARY_RELEASE of the instance or of a service instance, for an SCP or a SEPP too; and, beside service instances that stay REGISTERED, only some of them may have it. -/
abbrev canaryMayBeTheStatus : Rule (NrfSent "Canary Release by the status") where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP", "SEPP"]
  applies x := x.asksFor [.putProfile] = true ∧ x.is .canaryCondition = true
  demands x := ∃ c ∈ canariesIn x.json, textAt c "nfStatus" = some "CANARY_RELEASE" ∨ textAt c "nfServiceStatus" = some "CANARY_RELEASE"
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"CANARY_RELEASE\",\"selectionConditions\":{\"supiRangeList\":[{\"start\":\"1234511111\",\"end\":\"1234599999\"}]}}", told := [(.canaryCondition, true)] }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"REGISTERED\",\"canaryRelease\":true,\"selectionConditions\":{\"supiRangeList\":[{\"start\":\"1234511111\",\"end\":\"1234599999\"}]}}", told := [(.canaryCondition, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def canaryMayBeTheStatus.watch : Watch canaryMayBeTheStatus where read := nrfMessages "Canary Release by the status"

/-- The words that combine conditions, wherever they stand in the selection conditions of a profile. -/
def combinations (j : Json) : List String := ((objectsIn 32 j).flatMap fun o => (o.values "selectionConditions").flatMap namesIn).filter ["and", "or"].contains

/-- The conditions for the selection of a producer in Canary Release condition may be combined with the operators "and" and "or". -/
abbrev conditionsMayBeCombined : Rule (NrfSent "combination of selection conditions") where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.putProfile] = true ∧ x.is .canaryCondition = true
  demands x := combinations x.json ≠ []
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"CANARY_RELEASE\",\"selectionConditions\":{\"or\":[{\"consumerNfTypes\":[\"NEF\"]},{\"serviceFeature\":2}]}}", told := [(.canaryCondition, true)] }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"CANARY_RELEASE\",\"selectionConditions\":{\"supiRangeList\":[{\"start\":\"1234511111\",\"end\":\"1234599999\"}]}}", told := [(.canaryCondition, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionsMayBeCombined.watch : Watch conditionsMayBeCombined where read := nrfMessages "combination of selection conditions"

/-- What the selection conditions of a profile may be about, by the names of their attributes: the NF type of the consumer, a feature, ranges of SUPIs, GPSIs, IMPUs and IMPIs, PEIs, ranges of TAIs, DNNs. -/
def conditionNames : List String := ["consumerNfTypes", "serviceFeature", "supiRangeList", "gpsiRangeList", "impuRangeList", "impiRangeList", "peiList", "taiRangeList", "dnnList"]
def conditionsIn (j : Json) : List String := ((objectsIn 32 j).flatMap fun o => (o.values "selectionConditions").flatMap namesIn).filter conditionNames.contains

/-- The selection conditions may name the NF types of the consumers, a feature that the consumer needs, certain UEs by their SUPI, GPSI, IMPU, IMPI or PEI, the tracking areas where the UE camps, or DNNs. -/
abbrev conditionsMayBeOfTheseKinds : Rule (NrfSent "kinds of selection conditions") where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.putProfile] = true ∧ x.is .canaryCondition = true
  demands x := conditionsIn x.json ≠ []
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"CANARY_RELEASE\",\"selectionConditions\":{\"supiRangeList\":[{\"start\":\"1234511111\",\"end\":\"1234599999\"}]}}", told := [(.canaryCondition, true)] }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"CANARY_RELEASE\"}", told := [(.canaryCondition, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionsMayBeOfTheseKinds.watch : Watch conditionsMayBeOfTheseKinds where read := nrfMessages "kinds of selection conditions"

/-! ## Updates and heart-beats -/

/-- A partial update of a profile, of shared data or of a subscription has the latest entity tag that the NRF gave for this resource in the If-Match header. -/
abbrev entityTagIsSentBack : Rule (NrfSent "precondition of an update") where
  sources := [⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "6.1.2.2.5"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.asksFor [.updateProfile, .updateSharedData, .updateSubscription] = true ∧ x.known "latest entity tag" ≠ []
  demands x := ∃ t ∈ x.known "latest entity tag", x.header "if-match" = some t
  respected := { sent := nrfAsk .updateProfile "[{\"op\":\"replace\",\"path\":\"/capacity\",\"value\":50}]" (headers := [("if-match", "7")]) (facts := [.known "latest entity tag" "7"]) }
  broken := { sent := nrfAsk .updateProfile "[{\"op\":\"replace\",\"path\":\"/capacity\",\"value\":50}]" (facts := [.known "latest entity tag" "7"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entityTagIsSentBack.watch : Watch entityTagIsSentBack where read := nrfMessages "precondition of an update"

/-- A heart-beat has no If-Match header: 5.2.2.3.2 says it of one that changes no attribute of the profile, 6.1.2.2.5 of every heart-beat. -/
abbrev heartBeatHasNoPrecondition : Rule (NrfSent "precondition of a heart-beat") where
  sources := [⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "6.1.2.2.5"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.heartBeat] = true
  demands x := x.header "if-match" = none
  respected := { sent := nrfAsk .heartBeat "[{\"op\":\"replace\",\"path\":\"/nfStatus\",\"value\":\"REGISTERED\"}]", told := [(.nothingModified, true)] }
  broken := { sent := nrfAsk .heartBeat "[{\"op\":\"replace\",\"path\":\"/nfStatus\",\"value\":\"REGISTERED\"}]" (headers := [("if-match", "7")]), told := [(.nothingModified, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartBeatHasNoPrecondition.watch : Watch heartBeatHasNoPrecondition where read := nrfMessages "precondition of a heart-beat"

/-- A heart-beat may tell the load of the NF and that of its services as well. -/
abbrev heartBeatMayTellTheLoad : Rule (NrfSent "load in a heart-beat") where
  sources := [⟨"29.510", "5.2.2.3.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.heartBeat] = true
  demands x := ∃ i ∈ patchItems x.json, lastSegment i.2.1 = "load"
  respected := { sent := nrfAsk .heartBeat "[{\"op\":\"replace\",\"path\":\"/nfStatus\",\"value\":\"REGISTERED\"},{\"op\":\"replace\",\"path\":\"/load\",\"value\":50}]" }
  broken := { sent := nrfAsk .heartBeat "[{\"op\":\"replace\",\"path\":\"/nfStatus\",\"value\":\"REGISTERED\"}]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartBeatMayTellTheLoad.watch : Watch heartBeatMayTellTheLoad where read := nrfMessages "load in a heart-beat"

/-! ## Subscriptions -/

/-- A consumer with several subscriptions in the NRF gives another callback URI for each. -/
abbrev callbackUrisAreDistinct : Rule (NrfSent "callback URI of a subscription") where
  sources := [⟨"29.510", "5.2.2.5.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribe] = true ∧ x.known "callback URI of another subscription" ≠ []
  demands x := ∀ u ∈ textAt x.json "nfStatusNotificationUri", u ∉ x.known "callback URI of another subscription"
  respected := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\"}" (facts := [.known "callback URI of another subscription" "https://amf1.example.com/notify/6"]) }
  broken := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\"}" (facts := [.known "callback URI of another subscription" "https://amf1.example.com/notify/7"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackUrisAreDistinct.watch : Watch callbackUrisAreDistinct where read := nrfMessages "callback URI of a subscription"

/-- A subscription may have the header 3gpp-Sbi-Notif-Accepted-Encoding, with the content codings that the receiver of the notifications supports. -/
abbrev acceptedEncodingsMayBeSaid : Rule (NrfSent "encodings of the notifications") where
  sources := [⟨"29.510", "5.2.2.5.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribe] = true
  demands x := (x.header "3gpp-sbi-notif-accepted-encoding").isSome = true
  respected := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\"}" (headers := [("3gpp-sbi-notif-accepted-encoding", "gzip")]) }
  broken := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedEncodingsMayBeSaid.watch : Watch acceptedEncodingsMayBeSaid where read := nrfMessages "encodings of the notifications"

/-- A subscription may suggest until when it is to be kept. -/
abbrev validityMayBeSuggested : Rule (NrfSent "suggested validity") where
  sources := [⟨"29.510", "5.2.2.5.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribe] = true
  demands x := x.json.has "validityTime" = true
  respected := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\"}" }
  broken := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityMayBeSuggested.watch : Watch validityMayBeSuggested where read := nrfMessages "suggested validity"

/-- A subscription may list the attributes of the profile, vendor-specific ones included, whose changes are to be notified, or those whose changes are not. -/
abbrev monitoredAttributesMayBeListed : Rule (NrfSent "attributes to monitor") where
  sources := [⟨"29.510", "5.2.2.5.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribe] = true
  demands x := ∃ c ∈ x.json.values "notifCondition", c.has "monitoredAttributes" = true ∨ c.has "unmonitoredAttributes" = true
  respected := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"notifCondition\":{\"monitoredAttributes\":[\"/nfStatus\"]}}" }
  broken := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoredAttributesMayBeListed.watch : Watch monitoredAttributesMayBeListed where read := nrfMessages "attributes to monitor"

/-- A subscription may be for one NF instance, or for a set of them that the attribute `subscrCond` describes. -/
abbrev subscriptionMayNameItsNfs : Rule (NrfSent "NFs of a subscription") where
  sources := [⟨"29.510", "5.2.2.5.1"⟩, ⟨"29.510", "5.2.2.5.2"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.subscribe] = true
  demands x := x.json.has "subscrCond" = true
  respected := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"subscrCond\":{\"nfType\":\"UDM\"}}" }
  broken := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionMayNameItsNfs.watch : Watch subscriptionMayNameItsNfs where read := nrfMessages "NFs of a subscription"

/-- The Location header of the response to the exchange that this one goes on from. -/
def locationFollowed {a : String} (x : NrfSent a) : Option String := (x.follows.bind (·.response)).bind fun r => headerIn r.headers "location"
/-- The request goes to this URI, absolute or without scheme and authority. -/
def goesTo (r : Http.Request) (uri : String) : Bool := match Http.Uri.read uri with
  | some u => sameText u.authority r.uri.authority && u.path == r.path && u.query == r.query
  | none => (Http.target uri.toList) == (r.path, r.query)

/-- A subscription is updated or removed at the URI that came in the Location header of the response 201 that created it. -/
abbrev subscriptionUriIsTheOneReceived : Rule (NrfSent "URI of a subscription") where
  sources := [⟨"29.510", "5.2.2.5.6"⟩, ⟨"29.510", "5.2.2.7.2"⟩, ⟨"29.510", "5.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.updateSubscription, .unsubscribe, .unsubscribeRoutingInfo] = true ∧ x.relays = none ∧ isIndirect x.sent.facts = false ∧ locationFollowed x ≠ none
  demands x := ∀ l ∈ locationFollowed x, goesTo x.request l = true
  respected := { sent := nrfAsk .unsubscribe, follows := some ⟨nrfRequest .subscribe "{}", some (nrfResponse 201 "{}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/subscriptions/2a58bf47")])⟩ }
  broken := { sent := nrfAsk .unsubscribe (id := "7"), follows := some ⟨nrfRequest .subscribe "{}", some (nrfResponse 201 "{}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/subscriptions/2a58bf47")])⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionUriIsTheOneReceived.watch : Watch subscriptionUriIsTheOneReceived where read := nrfMessages "URI of a subscription"

/-! ## Discovery and other queries -/

/-- An SCP may ask for complete profiles, the authorization attributes included, when it subscribes to NF instances and when it discovers them. -/
abbrev completeProfileMayBeRequested : Rule (NrfSent "complete profiles") where
  sources := [⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.3.2.2.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.asksFor [.subscribe, .discover] = true ∧ x.sent.sender.kind = .scp
  demands x := isTrue x.json "completeProfileSubscription" = true ∨ x.asked "complete-profile" = ["true"]
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&complete-profile=true") (sender := nrfScp) }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF") (sender := nrfScp) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeProfileMayBeRequested.watch : Watch completeProfileMayBeRequested where read := nrfMessages "complete profiles"

/-- A request for the list of the registered NF instances may have filter criteria and pagination parameters in its query. -/
abbrev filtersMayLimitTheList : Rule (NrfSent "filters of a list") where
  sources := [⟨"29.510", "5.2.2.8.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.listInstances] = true
  demands x := x.query ≠ []
  respected := { sent := nrfAsk .listInstances (query := some "nf-type=UDM&limit=5") }
  broken := { sent := nrfAsk .listInstances }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filtersMayLimitTheList.watch : Watch filtersMayLimitTheList where read := nrfMessages "filters of a list"

/-- When a discovery result gave NF instances in a map, the consumer may get their profiles with a new discovery request that names one instance, or a list of instances that one NRF holds. -/
abbrev profilesMayBeFetchedByInstance : Rule (NrfSent "profiles of the instances found") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.is .instancesFoundInMap = true
  demands x := x.asked "target-nf-instance-id" ≠ [] ∨ x.asked "target-nf-instance-id-list" ≠ []
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&target-nf-instance-id=4947a69a-f61b-4bc1-b9da-47c9c5d14b64"), told := [(.instancesFoundInMap, true)] }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF"), told := [(.instancesFoundInMap, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profilesMayBeFetchedByInstance.watch : Watch profilesMayBeFetchedByInstance where read := nrfMessages "profiles of the instances found"

/-- A discovery request for NF instances found in a map has `nrf-disc-uri`, with the URI of the discovery service of the NRF that holds their profiles, when this URI came with the instances and the request goes to another NRF. -/
abbrev holdingNrfIsNamed : Rule (NrfSent "NRF that holds the profiles") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ (x.asked "target-nf-instance-id" ≠ [] ∨ x.asked "target-nf-instance-id-list" ≠ []) ∧ x.known "nrfDiscApiUri" ≠ [] ∧ x.isNot .sentToTheHoldingNrf = true
  demands x := ∃ u ∈ x.known "nrfDiscApiUri", x.asked "nrf-disc-uri" = [u]
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&target-nf-instance-id=4947a69a-f61b-4bc1-b9da-47c9c5d14b64&nrf-disc-uri=https%3A%2F%2Fnrf2.example.com%2Fnnrf-disc%2Fv1") (facts := [.known "nrfDiscApiUri" "https://nrf2.example.com/nnrf-disc/v1"]), told := [(.sentToTheHoldingNrf, false)] }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&target-nf-instance-id=4947a69a-f61b-4bc1-b9da-47c9c5d14b64") (facts := [.known "nrfDiscApiUri" "https://nrf2.example.com/nnrf-disc/v1"]), told := [(.sentToTheHoldingNrf, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holdingNrfIsNamed.watch : Watch holdingNrfIsNamed where read := nrfMessages "NRF that holds the profiles"

/-- A consumer that knows the identity of the NRF set may discover the instances of this set, with a request for the NF type "NRF" and this NF set. -/
abbrev nrfSetMayBeDiscovered : Rule (NrfSent "instances of an NRF set") where
  sources := [⟨"29.510", "5.3.1"⟩, ⟨"29.510", "5.3.2.1"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.is .nrfInSet = true ∧ x.known "NRF Set ID" ≠ []
  demands x := x.asked "target-nf-type" = ["NRF"] ∧ ∃ s ∈ x.known "NRF Set ID", x.asked "target-nf-set-id" = [s]
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=NRF&requester-nf-type=AMF&target-nf-set-id=set12.nrfset.5gc.mnc012.mcc345") (facts := [.known "NRF Set ID" "set12.nrfset.5gc.mnc012.mcc345"]), told := [(.nrfInSet, true)] }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF") (facts := [.known "NRF Set ID" "set12.nrfset.5gc.mnc012.mcc345"]), told := [(.nrfInSet, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfSetMayBeDiscovered.watch : Watch nrfSetMayBeDiscovered where read := nrfMessages "instances of an NRF set"

/-- The message says that it is about local routing information: in the query when this is asked for, otherwise in the body. -/
def saysLocal {a : String} (x : NrfSent a) : Bool := if x.opIn [.getRoutingInfo] then x.asked "local" == ["true"] else isTrue x.json "localInd"

/-- A request for local SCP domain routing information, a subscription to its changes and a notification of them say that it is local: with `local` set to true in the query, or `localInd` set to true in the body. -/
abbrev localRoutingIsSaid : Rule (NrfSent "local routing information") where
  sources := [⟨"29.510", "5.3.2.3"⟩, ⟨"29.510", "5.3.2.4"⟩, ⟨"29.510", "5.3.2.5"⟩]
  strength := .must
  actors := ["SCP", "NRF"]
  applies x := x.asksFor [.getRoutingInfo, .subscribeRoutingInfo, .notifyRoutingInfo] = true ∧ x.is .localRouting = true
  demands x := saysLocal x = true
  respected := { sent := nrfAsk .getRoutingInfo (query := some "local=true") (sender := nrfScp), told := [(.localRouting, true)] }
  broken := { sent := nrfAsk .subscribeRoutingInfo "{\"callbackUri\":\"https://scp1.example.com/n\"}" (sender := nrfScp), told := [(.localRouting, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localRoutingIsSaid.watch : Watch localRoutingIsSaid where read := nrfMessages "local routing information"

/-! ## Across networks -/

/-- A consumer other than an NRF sends its subscriptions, their updates and removals, and its discovery requests to an NRF of its own PLMN, for NF instances in another PLMN too. -/
abbrev ownNrfIsAsked : Rule (NrfSent "NRF of the own network") where
  sources := [⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.2.2.5.3"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.7.3"⟩, ⟨"29.510", "5.3.1"⟩, ⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.3"⟩, ⟨"29.510", "5.3.2.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.subscribe, .updateSubscription, .unsubscribe, .discover] = true ∧ x.byNrf = false ∧ x.sent.sender.network ≠ "" ∧ (x.sent.next.any fun n => n.nfType == "NRF" && n.network != "") = true
  demands x := ∀ n ∈ x.sent.next, n.network = x.sent.sender.network
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF") }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF") (to := homeNrf) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownNrfIsAsked.watch : Watch ownNrfIsAsked where read := nrfMessages "NRF of the own network"

/-- The request names the network where the NF instances are: in the body of a subscription, in the query of a discovery request, at the start of the identity of a subscription that exists. -/
def namesTarget {a : String} (x : NrfSent a) (network : String) : Bool :=
  if x.opIn [.subscribe] then namesNetwork (.array (x.json.values "plmnId" ++ (x.json.values "nid"))) network
  else if x.opIn [.discover] then (x.asked "target-plmn-list" ++ x.asked "target-snpn").any fun t => namesNetwork ((Json.read (ascii t)).getD .null) network
  else startsWithText (percentDecode x.resource) (subscriptionPrefix network)

/-- A consumer that wants NF instances of another PLMN names this PLMN: in the subscription data, in the parameter `target-plmn-list` of a discovery request and, to update or to remove a subscription, by the identity of the network at the start of the subscription identity. -/
abbrev homeNetworkIsNamed : Rule (NrfSent "network of the target") where
  sources := [⟨"29.510", "5.2.2.5.3"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.7.3"⟩, ⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.subscribe, .discover, .updateSubscription, .unsubscribe] = true ∧ x.byNrf = false ∧ x.is .targetInOtherNetwork = true ∧ x.known "target network" ≠ []
  demands x := ∀ n ∈ x.known "target network", namesTarget x n = true
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&target-plmn-list=%5B%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D%5D") (facts := [.known "target network" "999-01"]), told := [(.targetInOtherNetwork, true)] }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF") (facts := [.known "target network" "999-01"]), told := [(.targetInOtherNetwork, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeNetworkIsNamed.watch : Watch homeNetworkIsNamed where read := nrfMessages "network of the target"

/-- A consumer that looks for NF producers of a UE and cannot tell the target PLMN gives the identity of the UE in `gpsi`, and `target-nw-resolution` set to true. -/
abbrev unknownNetworkIsToBeResolved : Rule (NrfSent "resolution of the target network") where
  sources := [⟨"29.510", "5.3.2.2.6"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.discover] = true ∧ x.byNrf = false ∧ x.is .targetNetworkUnknown = true
  demands x := x.asked "gpsi" ≠ [] ∧ x.asked "target-nw-resolution" = ["true"]
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&gpsi=msisdn-33612345678&target-nw-resolution=true"), told := [(.targetNetworkUnknown, true)] }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&gpsi=msisdn-33612345678"), told := [(.targetNetworkUnknown, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownNetworkIsToBeResolved.watch : Watch unknownNetworkIsToBeResolved where read := nrfMessages "resolution of the target network"

/-- The query parameters that offer the selection of the producer in the target domain, with and without delegated discovery. -/
def selectionOffers : List String := ["ind-com-with-del-disc", "ind-com-wo-del-disc"]
def offersSelection {a : String} (x : NrfSent a) : Bool := selectionOffers.any fun p => x.asked p == ["true"]
/-- The request that is carried on has this query parameter, set to true. -/
def receivedOffer {a : String} (x : NrfSent a) (p : String) : Bool := x.relays.any fun t => ({ sent := { x.sent with request := t.request } } : NrfSent a).asked p == ["true"]

/-- For NF producers in another PLMN, an SCP may say in its discovery request that it supports the selection in the target domain, with delegated discovery, without it, or both. -/
abbrev scpMayOfferSelectionAtTheTarget : Rule (NrfSent "offer of an SCP") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.sent.sender.kind = .scp ∧ x.is .targetInOtherNetwork = true ∧ x.is .selectionAtTargetSupported = true
  demands x := offersSelection x = true
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true") (sender := nrfScp), told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true)] }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF") (sender := nrfScp), told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayOfferSelectionAtTheTarget.watch : Watch scpMayOfferSelectionAtTheTarget where read := nrfMessages "offer of an SCP"

/-- An NRF that supports the selection in the target domain may give the offer that it received from an SCP in the discovery request that it sends to the other PLMN. -/
abbrev nrfMayPassOnTheOffer : Rule (NrfSent "offer of a serving NRF") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.asksFor [.discover] = true ∧ x.byNrf = true ∧ x.is .targetInOtherNetwork = true ∧ x.is .selectionAtTargetSupported = true ∧ (selectionOffers.any (receivedOffer x)) = true
  demands x := offersSelection x = true
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true") (sender := anNrf) (to := homeNrf), told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true)], relays := some ⟨nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true"), none⟩ }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF") (sender := anNrf) (to := homeNrf), told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true)], relays := some ⟨nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true"), none⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfMayPassOnTheOffer.watch : Watch nrfMayPassOnTheOffer where read := nrfMessages "offer of a serving NRF"

/-- An NRF does not offer to the other PLMN a way of selection in the target domain that the SCP did not offer to it, nor any when it does not support this itself. -/
abbrev nrfInventsNoOffer : Rule (NrfSent "offer that nobody made") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.discover] = true ∧ x.byNrf = true ∧ x.is .targetInOtherNetwork = true ∧ x.relays ≠ none
  demands x := ∀ p ∈ selectionOffers, x.isNot .selectionAtTargetSupported = true ∨ receivedOffer x p = false → x.asked p = []
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true") (sender := anNrf) (to := homeNrf), told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true)], relays := some ⟨nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true"), none⟩ }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true") (sender := anNrf) (to := homeNrf), told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true)], relays := some ⟨nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF"), none⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfInventsNoOffer.watch : Watch nrfInventsNoOffer where read := nrfMessages "offer that nobody made"

end FiveG.Nrf
