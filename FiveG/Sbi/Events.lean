import FiveG.Gtpu.Events
import FiveG.Http

/-! What can happen on the service based interfaces of the core (29.500), and how to write it down. Every service of the core shares this vocabulary: a consumer, a producer, the SCPs and SEPPs between them, a request on its way through them, and what each knew when it sent it.
Every rule in `FiveG/Sbi/` reads its situations from this vocabulary and from nothing else. A service that needs more adds to it: a new act, fact, finding or deed at the end of its list, a new field with a default value at the end of a structure.

## Writing a course of events

A course of events is a `List Event`. A node is a name of your choice for one HTTP endpoint: `"AMF 1"`, `"SCP"`.

    say 1 0 "AMF" (SbiAct.configured { nfType := "AMF", instanceId := "548...", network := "123-45" }),
    say 2 0 "SCP" (SbiAct.configured { kind := .scp, fqdn := "scp1.example.com" }),
    asks 3 10 "AMF" "SCP" 1 someRequest [.communication .delegated],
    asks 4 20 "SCP" "UDM" 2 sameRequest [] (some 1),
    answers 5 30 "UDM" "SCP" 2 someResponse,
    answers 6 40 "SCP" "AMF" 1 sameResponse [] (some 2)

* `say number time node act` is something that one node does, decides, finds or is. `SbiAct` lists all that can be said. `say` and `story` are those of `FiveG/Gtpu/Events.lean`. Numbers increase. **The time is in microseconds.**
* `asks number time client server exchange request facts relays` is a request that leaves the client and reaches the server. `answers number time server client exchange response facts relays` is the response to it. The messages are those of `FiveG/Http.lean`; the names of their headers are in lower case, and `:authority` is the header `host`.
* `exchange` is a number of your choice for one request and its responses **between two nodes next to each other**, that is for one HTTP/2 stream. It is different for each request of the whole course, also for a request sent again. All acts name a message by it.
* `relays` is how a message goes through an SCP, a SEPP or a proxy: it is the exchange, on the other side of the same node, whose request, or whose response, this message carries on. `none`: the node originates the message. A request that an SCP makes for itself, such as an NF discovery, relays nothing.
* `facts` is **what the sender knew when it sent this message**. See `SbiFact`. Never write there what only the receiver knows.
* A packet of protocol `http`, as `FiveG/Http.lean` writes it, is read too: a request opens an exchange, and a final response answers the oldest open one between the same two nodes. It has no fact and relays nothing.

A consumer is the client of a service request and the server of a notification or callback request; a producer is the reverse. The fact `callback` tells the two sorts of requests apart. Whoever is not said to be `configured` is never judged, nor is a node configured with `judged := false`: write this for a peer whose identity matters and whose behaviour does not.

## Order

* `configured` comes first, for each node.
* What a node finds in a message (`finds`) comes after this message and **before the node answers it or relays it**: the answer is judged on all that was found before.
* What a node does with a message (`does`, `understands`, `selects`, `treatsAs`, `rebinds`...) comes after it, at any time.
* `settled` says that the node had all the time that it needs: an acknowledgement of a PING, a new connection or a retry that was due and did not come will not come. Without it, nothing is missed.

## What is remembered, and what changes it

* `configured`: the first one makes the node exist. A later one replaces the whole description of the node, and nothing else: exchanges, connections, keys and failures stay.
* A request: opens the exchange. If the number is already used, the new request replaces the old one, with its response and all that was found in it. With the fact `retryOf`, it counts as one more attempt of the first request of the row; the first request stays as it was. The first idempotency key that a client uses belongs to its request for ever, and to all the retries of it.
* A final response: ends the exchange, and the exchange stays known. A second final response replaces the first. An interim response (1xx) changes nothing. When it is a 500 with the cause NF_FAILOVER, the target of the request counts as failed for the client, until `availableAgain`; with NF_SERVICE_FAILOVER, only the service instance, or the service, that the request was for. The target is the `"target instance"`, or the authority of the URI if the client does not know it; `availableAgain` names it in the same way, and forgets the failures of its services too.
* `finds`: adds to what this node found in the exchange. Nothing is taken back.
* `connects`: opens a connection, or replaces the one that has this number at the same node. If a new connection to this peer was due, it no longer is. `streamsExhausted`: the connection has no stream left, and a new one to the same peer is due. `goesAway`: says nothing more than itself. `closes`: the connection is gone; one that was exhausted no longer counts for its peer.
* `receivesPing`: an acknowledgement is due on this connection. `acknowledgesPing`: one of those due is no longer due. `sendsPing`: the last PING of the connection is this one.
* `notProcessed`: a retry of this exchange is due. It no longer is when a request says that it is `retryOf` it.
* `allocatesGroup`: the group identifier is taken, for ever.
* `limitsRetries`: replaces the limit of this node.
* `settled`: whatever was due at this node is no longer waited for. Nothing else changes.
* No other act changes anything.

## What is not written

* **Messages are complete**: the headers of a message are all its headers. If a request is not written, it was not sent.
* **Everything else is optional.** A fact that is not written is not known, and a rule that depends on it says nothing: write `known`, `communication`, `callback` and the others when the course has to be judged on them. An act with `false` says that something was not done; the absence of the act says nothing.
* `known thing value` gives the truth that a header must tell. The things are those of the tables `mandatoryMeanings`, `bindingMeanings` and `optionalMeanings` of `FiveG/Sbi/Values.lean`, and those listed at `SbiFact`. A thing written otherwise is ignored.

A request without the fact `callback` is taken as a service request. -/
namespace FiveG.Sbi
open FiveG.NrRlc (Octets placeIn)
open FiveG.Gtpu (Packs pack unpack packsIn join partsOf part Said say story)

deriving instance DecidableEq for Http.Request, Http.Response, Http.Message

/-! ## Nodes -/

/-- What stands at an HTTP endpoint. `nf`: a network function, the NRF included. `httpProxy`: an HTTP proxy that is neither an SCP nor a SEPP.
From: 29.500 5.2.2.2, 29.500 5.2.7.4 -/
inductive SbiNodeKind where
  | nf
  | scp
  | sepp
  | httpProxy
deriving DecidableEq

/-- An HTTP endpoint of the service based architecture. An empty text means not known, or none.
* `nfType`: a value of the enumeration NFType, such as `"AMF"`. `instanceId`: its NF instance ID. `fqdn`: its name in the network. `network`: its PLMN as `"123-45"`, or its SNPN as `"123-45-000007ed9d5"`.
* `represents`: for a SEPP, the networks for which the sending SEPP stands: its own for a sending SEPP, those of its peer for a receiving one.
* `detectsDuplicates`: it supports the detection of duplicated request messages.
* `judged`: the rules look at what it does.
From: 29.500 5.2.2.2, 29.500 5.2.8 -/
structure SbiNode where
  kind : SbiNodeKind := .nf
  nfType : String := ""
  instanceId : String := ""
  fqdn : String := ""
  network : String := ""
  represents : List String := []
  detectsDuplicates : Bool := false
  judged : Bool := true
deriving DecidableEq

/-! ## Messages and what their sender knows -/

/-- How a request goes to its target: directly, through an SCP while the sender discovers the target itself, or through an SCP that discovers it.
From: 29.500 6.10.1
Also: communication model -/
inductive SbiRoute where
  | direct
  | indirect
  | delegated
deriving DecidableEq

/-- What the sender of a message knows about it when it sends it.
* `communication route`: how this request is sent. `selectionAtScp`: the SCP has to select or reselect the target NF.
* `callback operation version`: the request is a notification or callback request; the name of the service operation as Annex B of 29.500 builds it, and the major version of the API. `eventNotification`: it is an event notification request.
* `createsSubscription`: the request creates a subscription. `givesCallback uri`: it gives this callback URI. `forSubscription exchange`: the notification is for the subscription created in this exchange.
* `factor parameter value`: an NF service discovery factor that the SCP needs to know, with the name and the value of the discovery parameter as 29.510 6.2.3.2.3.1 defines them.
* `known thing value`: the truth about something. Several facts with the same thing give several values. Beside the things of the tables of `FiveG/Sbi/Values.lean`:
  `"content needed"`, `"true"` or `"false"`: the procedure of the client needs mandatory information from the content of the response.
  `"message priority"`: the priority that has to be conveyed. `"access token"`: the OAuth 2.0 access token, obtained with the Client Credentials grant type, that authorizes this request. `"target network"`, `"source network"`: the networks of the target and of the source of the request, as in `SbiNode`.
  `"target instance"`, `"target service instance"`: the NF to which a request is meant to go. `"correlation ID"`: the correlationID of the notification endpoint. `"supported features"`: those of the producer.
  `"time of generation"`: the best approximation of it that the sender has, written as in 3gpp-Sbi-Sender-Timestamp. `"purpose between PLMNs"`: a value of N32Purpose. `"service of the request"`: the NF service name of the producer; `"scope of the resource"`: the scope that the API defines for this resource and operation.
  `"issue of the assertion"`, `"expiration of the assertion"`, `"audience of the assertion"`: those of the client credentials assertion, the times in seconds as in a JWT. The same with `"source assertion"` for the assertion of the source NF, and `"represented NF instance"` for its NF instance ID.
  `"retransmission"`, `"redirected to an alternative NF"`: `"true"` or `"false"`, for the request.
* `networkFromConfiguration`: the sender could not determine the source network uniquely, and took a configured value.
* `retryOf exchange`: this request repeats that one. `toAlternative`: it goes to another server than that one did. `firstServerOverloaded other`: the server of that one is overloaded; `other`: there is an alternative server.
* `updatesSeveral`: the Binding Indication replaces one that was given for several contexts. `exclusive`: the target resource was given with a Binding Indication that has `no-redundancy`. `receiverKnowsNoRedundancy b`: the receiver is known to support this parameter, or not. `updatedBinding`: the message is the occasion to tell a changed Binding Indication.
* `excludes level id`: the sender knows an NF, or a part of it, that the SCP shall not select: `"nfservinst"`, `"nfserviceset"`, `"nfinst"` or `"nfset"`, and its identifier.
* `tlsWithTargetHeader`: between SEPPs, TLS is used with the 3gpp-Sbi-Target-apiRoot header.
* `fromCache`: a proxy returns this response from its cache. `createdElsewhere`: the resource is created in another NF service producer than the one addressed. `redirectsTo kind`: the response sends the client to another SCP or SEPP. `selected`: the SCP selected or reselected the server for this request. `selectionInTargetNetwork`: NF selection at the target PLMN is possible.
* `overloaded`: the sender is overloaded. `intermediate`: the sender subscribes on behalf of another NF. `sameContextAs exchange`: the request is for the same resource or context as that one.
From: 29.500 5.2.2.2, 29.500 5.2.3.2.1, 29.500 5.2.3.3.1, 29.500 5.2.8 -/
inductive SbiFact where
  | communication (route : SbiRoute)
  | selectionAtScp
  | callback (operation : String) (version : Nat)
  | eventNotification
  | createsSubscription
  | givesCallback (uri : String)
  | forSubscription (exchange : Nat)
  | factor (parameter value : String)
  | known (thing value : String)
  | networkFromConfiguration
  | retryOf (exchange : Nat)
  | toAlternative
  | firstServerOverloaded (other : Bool)
  | updatesSeveral
  | exclusive
  | receiverKnowsNoRedundancy (b : Bool)
  | updatedBinding
  | excludes (level id : String)
  | tlsWithTargetHeader
  | fromCache
  | createdElsewhere
  | redirectsTo (kind : SbiNodeKind)
  | selected
  | selectionInTargetNetwork
  | overloaded
  | intermediate
  | sameContextAs (exchange : Nat)
deriving DecidableEq

/-- A message between two nodes next to each other. `exchange`, `relays`, `facts`: see "Writing a course of events".
From: 29.500 5.2.6 -/
structure SbiMessage where
  exchange : Nat
  message : Http.Message
  facts : List SbiFact := []
  relays : Option Nat := none
deriving DecidableEq

/-! ## What a node finds in a message -/

/-- What the receiver of a message finds in it, or finds out when it tries to fulfil it.
* `methodUnknownToApi`: no resource of the API supports the method. `noSuchResource`. `methodNotForResource supported`: others of the API support it, this one does not; `supported`: the methods that this one supports.
* `notCompliant`: information elements or query parameters break the OpenAPI schema. `unknownElements`: the body has unknown information elements, and is compliant with the schema. `unsupportedFormat`: the content format is not supported.
* `unsupportedPatch supported`: neither are the patch documents of a PATCH request; the media types of those that are, for this resource. `bothPatchDocuments supported`: it has a JSON Merge Patch and a JSON Patch, and only this one is supported. `patchHasUnknown specified`: it modifies unknown attributes beside known ones; `specified`: the API says explicitly that both are implemented.
* `tooLarge`: more content than the node can process. `alreadyExists uri`: a POST that creates a resource would give one equivalent to this one. `loop`: the request goes round in a loop. `excessiveTraffic`: this client sends so much that it may lead to an overload.
* `unsupportedQuery names ruled`: these query parameters are not supported; `ruled`: the API says otherwise what to do with them.
* `failure cause invalid`: the request cannot be served because of this error, by its name in the tables of 29.500 5.2.7.2 or 5.2.7.4. `invalid`: the elements, query parameters or headers that are unsupported, missing or incorrect, as 29.571 5.2.4.6 writes them.
* `noCodeApplies client`: it fails, and no status code of the tables is similar to the reason; `client`: the error is on the client side.
* `duplicate`: it repeats a request that has been processed. `wrongFixedPath`: its URI has an error before the first variable part of the `apiSpecificResourceUriPart`.
From: 29.500 5.2.7.2, 29.500 5.2.7.3, 29.500 5.2.7.4, 29.500 5.2.9 -/
inductive SbiFinding where
  | methodUnknownToApi
  | noSuchResource
  | methodNotForResource (supported : List String)
  | notCompliant
  | unknownElements
  | unsupportedFormat
  | unsupportedPatch (supported : List String)
  | bothPatchDocuments (supported : String)
  | patchHasUnknown (specified : Bool)
  | tooLarge
  | alreadyExists (uri : String)
  | loop
  | excessiveTraffic
  | unsupportedQuery (names : List String) (ruled : Bool)
  | failure (cause : String) (invalid : List String)
  | noCodeApplies (client : Bool)
  | duplicate
  | wrongFixedPath
deriving DecidableEq

/-! ## What a node does with a message -/

/-- What a node does with a message that it received, or because of it.
* With its elements: `discardsUnknown`, the unknown information elements; `processesRest`; `stopsWithError`: it stops processing the response and goes to its error handling.
* With a PATCH: `modifiesKnown`, `modifiesUnknown`: it implements the modifications for the known, the unknown attributes; `skipsUnknown`: it discards those for the unknown ones; `ignoresPatch`: it ignores the patch document that it does not support.
* With a response, when the API does not define its code: `waitsForFinal`: it discards it and waits for the final one. `takesAsSuccess`, `parsesContent`, `takesAsFailure`. `retriesAtLocation`: it sends the request to the URI of the Location header with the same method. `correctsAndResends`. `goesToErrorHandling`: it stops and handles the error.
* `enforcesOverload`: it applies the overload control information of the message. `ignoresTimerExtension`: it ignores the Extend-Registration-Timer parameter.
* `evaluatesPurpose`: a SEPP evaluates the 3gpp-Sbi-Interplmn-Purpose header against its policy. `verifiesNetwork`: it verifies the 3gpp-Sbi-Originating-Network-Id header.
* `recognizesDuplicate`: it uses the idempotency key to determine that the request is duplicated. `answersFromState`: it answers a duplicate from the current state of the resource, as the original has been processed. `forgetsKey`: it considers the idempotency key as expired; its timer has run out.
* `selectsAlternative`: after a failover, it reselects an alternative NF. `usesRequestInfo`: it uses the 3gpp-Sbi-Request-Info header, for example to determine whether it accepts the request. `reconcilesState`: it uses a mechanism of the API to bring the state of the resource in agreement, after a retry of this request through a new TCP connection.
From: 29.500 5.2.3.2.1, 29.500 5.2.7.2, 29.500 5.2.7.3, 29.500 5.2.8 -/
inductive SbiDeed where
  | discardsUnknown
  | processesRest
  | stopsWithError
  | modifiesKnown
  | modifiesUnknown
  | skipsUnknown
  | ignoresPatch
  | waitsForFinal
  | takesAsSuccess
  | parsesContent
  | takesAsFailure
  | retriesAtLocation
  | correctsAndResends
  | goesToErrorHandling
  | enforcesOverload
  | ignoresTimerExtension
  | evaluatesPurpose
  | verifiesNetwork
  | recognizesDuplicate
  | answersFromState
  | forgetsKey
  | selectsAlternative
  | usesRequestInfo
  | reconcilesState
deriving DecidableEq

/-- An NF, or a part of it, by its identifiers. An empty text: not known.
From: 29.500 5.2.3.2.5 -/
structure SbiTarget where
  nfInstance : String := ""
  nfSet : String := ""
  serviceInstance : String := ""
  serviceSet : String := ""
deriving DecidableEq

/-- How an SCP chooses the target of a request. `reselected`: it does not take the target that the request designates. `used`: the headers, by their names in lower case, that it takes into account. `readsSelectionInfo`: it supports the 3gpp-Sbi-Selection-Info header.
From: 29.500 5.2.3.3.10, 29.500 5.2.3.2.7 -/
structure SbiSelection where
  chosen : SbiTarget
  reselected : Bool
  used : List String
  readsSelectionInfo : Bool := true
deriving DecidableEq

/-- A resource or session context that a client keeps with its Binding Indication. `uri`: the resource or callback URI. `servedBy`: what the Binding Indication kept so far names. `guami`: of the AMF that serves it, as JSON. `group`: its group identifier.
From: 29.500 5.2.3.2.6 -/
structure SbiContext where
  uri : String := ""
  servedBy : SbiTarget := {}
  guami : String := ""
  group : String := ""
deriving DecidableEq

/-! ## What a node can do -/

/-- A status code for a method, and what the API says of it. `needed`: the API definition requires it to be processed. `query`: the method has query parameters. `otherBody`: the API specifies another response body than ProblemDetails for it. `indirect`: the node supports indirect communication.
From: 29.500 5.2.7.1 -/
structure StatusUse where
  code : Nat
  method : String
  needed : Bool := false
  query : Bool := false
  otherBody : Bool := false
  indirect : Bool := false
deriving DecidableEq

/-- What a node can do.
* `processesHeader name inRequest`: the header, in requests or else in responses. `cacheDirective name`: of the Cache-Control header in responses.
* `processesStatus use`, `processesDetails use`: as a client, the status code, and a ProblemDetails with it. `generatesStatus use`: as a server. `forwardsStatus code`: at an SCP or a SEPP, from the server to the client.
* `handlesErrors stream`: HTTP/2 stream errors, or else connection errors. `serverPush`. `requestResponse`: the request and response exchange of HTTP/2. `connectionsToPeer n`: it can have so many connections to one peer at a time. `gracefulShutdown`: with a GOAWAY frame whose error code is NO_ERROR.
* `testsConnection asServer`: with a PING frame, acting as a server or else as a client. `pingIsConfigurable`: when and how often it sends PING frames follows the policy of the operator.
* `sendsNewOptional`: it can include a new optional information element in a message, also of a new type, without harm.
From: 29.500 5.2.2.2, 29.500 5.2.4, 29.500 5.2.5, 29.500 5.2.6, 29.500 5.2.7.1 -/
inductive SbiCapability where
  | processesHeader (name : String) (inRequest : Bool)
  | cacheDirective (name : String)
  | processesStatus (use : StatusUse)
  | processesDetails (use : StatusUse)
  | generatesStatus (use : StatusUse)
  | forwardsStatus (code : Nat)
  | handlesErrors (stream : Bool)
  | serverPush
  | requestResponse
  | connectionsToPeer (n : Nat)
  | gracefulShutdown
  | testsConnection (asServer : Bool)
  | pingIsConfigurable
  | sendsNewOptional
deriving DecidableEq

/-- Where a text is written as a part of a URI. `component`: a path segment or the value of a query parameter. `arrayInQuery`: the value of a query parameter that is an array of strings. `jsonAttribute`: a component of a URI in a JSON attribute. `headerParameter`: a component of a URI or of an absolute path in a header. `formBody`: a name or a value in a body of type `application/x-www-form-urlencoded`.
From: 29.500 5.2.10.2, 29.500 5.2.10.3 -/
inductive UriPlace where
  | component
  | arrayInQuery
  | jsonAttribute
  | headerParameter
  | formBody
deriving DecidableEq

/-! ## Acts -/

/-- All that can be said about a node, beside the messages that it sends. An `exchange` names a message that the node received, or sent; a `connection` is a number of your choice for an HTTP/2 connection of this node.
* `configured node`, `settled`: see "What is remembered".
* Connections: `connects connection peer version`: it has a connection to this peer, a host and port; `version` is the version of HTTP, `"2"`. `streamsExhausted connection`: no stream identifier is left. `goesAway connection error`: it sends a GOAWAY frame with this error code to shut the connection down gracefully. `closes connection unfinished`: it closes the connection after a GOAWAY frame was sent or received; `unfinished`: how many streams, not above the last one that the frame allows, are still in progress.
  `sendsPing`, `receivesPing`, `acknowledgesPing`. `connectionFails connection handled`: as a server, it detects the failure of the connection; `handled`: it follows the connection error handling of RFC 9113 5.4.1. `pushDisabled connection`: the client has set SETTINGS_ENABLE_PUSH to 0. `pushes connection`: as a server, it pushes a resource.
* Messages received: `finds exchange finding`, `does exchange deed b`: it does this, or it does not. `understands exchange thing values`: what it takes a header to mean, with the things of the table `absences` of `FiveG/Sbi/Bindings.lean`; `["all"]`: everything of that kind; `[]`: nothing is said. `treatsAs exchange status recognized`: as a client, it treats the response as if it had this status code; `recognized`: it recognizes the code received.
* Bindings and selection: `selects exchange selection`: an SCP chooses the target of the request. `rebinds exchange context b`: it uses the Binding Indication of the message from now on for this context. `reselects exchange chosen within backupSupported`: the preferred entity of the Binding Indication of the message is not reachable, and the node takes `chosen`; `within`: the identifiers of the sets or instances among which it looked for it; `backupSupported`: it supports the `backupnf` parameter.
  `callbackPrefix exchange unique`: whether the authority and the prefix of the callback URI in the message identify one consumer service instance, for the node that sent it. `identifiesPeer exchange who`: from an error received for a notification, it takes this authority, or authority and prefix, as the consumer concerned. `availableAgain target`: it considers a failed target as available. `allocatesGroup id`: it allocates a group identifier.
  `assumesInstance exchange last assumed`: the load or overload information received names a service instance without its NF; `last`: the last known NF instance ID of the sender; `assumed`: the one that the node takes. `requestsToken exchange uri`: it requests an access token for the NRF services at this URI, after a message with a 3gpp-Sbi-Nrf-Uri header.
* Retries: `notProcessed exchange`: its request was not processed: the stream is above the last one of a GOAWAY frame, or was reset with REFUSED_STREAM. `limitsRetries most`: the greatest number of times that it sends a request again; `none`: it has no limit. `serversOverloaded disabled`: all the possible servers are overloaded; `disabled`: its retries are disabled.
* URIs: `writes place meant written`: it writes these texts, one except for an array, as this part of a URI. `readsUri written understood`: it takes this part of a URI received to mean this text.
* `ranks first second`: of two messages with these priorities, it takes the first one as having the higher priority. `can capability b`. `defines ruleName headerName`: a specification defines a custom header, with this name for its ABNF rule.
From: none, it gathers in one place what 29.500 says can happen to a node -/
inductive SbiAct where
  | configured (node : SbiNode)
  | settled
  | connects (connection : Nat) (peer version : String)
  | streamsExhausted (connection : Nat)
  | goesAway (connection error : Nat)
  | closes (connection unfinished : Nat)
  | sendsPing (connection : Nat)
  | receivesPing (connection : Nat)
  | acknowledgesPing (connection : Nat)
  | connectionFails (connection : Nat) (handled : Bool)
  | pushDisabled (connection : Nat)
  | pushes (connection : Nat)
  | finds (exchange : Nat) (finding : SbiFinding)
  | does (exchange : Nat) (deed : SbiDeed) (b : Bool)
  | understands (exchange : Nat) (thing : String) (values : List String)
  | treatsAs (exchange status : Nat) (recognized : Bool)
  | selects (exchange : Nat) (selection : SbiSelection)
  | rebinds (exchange : Nat) (context : SbiContext) (b : Bool)
  | reselects (exchange : Nat) (chosen : String) (within : List String) (backupSupported : Bool)
  | callbackPrefix (exchange : Nat) (unique : Bool)
  | identifiesPeer (exchange : Nat) (who : String)
  | availableAgain (target : String)
  | allocatesGroup (id : String)
  | assumesInstance (exchange : Nat) (last assumed : String)
  | requestsToken (exchange : Nat) (uri : String)
  | notProcessed (exchange : Nat)
  | limitsRetries (most : Option Nat)
  | serversOverloaded (disabled : Bool)
  | writes (place : UriPlace) (meant : List String) (written : String)
  | readsUri (written understood : String)
  | ranks (first second : Nat)
  | can (capability : SbiCapability) (b : Bool)
  | defines (ruleName headerName : String)
deriving DecidableEq

/-! ## As lines of a capture

An act is a line `inside` whose words begin with `SBI`. A message is a packet of protocol `sbi` whose payload is the `SbiMessage` packed, as `FiveG/Gtpu/Events.lean` packs values. A value with several forms is the number of its form, then its parts. -/

/-- A text in UTF-8. -/
def utf8Of (s : String) : Octets := s.toList.flatMap fun c =>
  let n := c.toNat
  if n < 128 then [n.toUInt8] else if n < 2048 then [(192 + n / 64).toUInt8, (128 + n % 64).toUInt8]
  else if n < 65536 then [(224 + n / 4096).toUInt8, (128 + n / 64 % 64).toUInt8, (128 + n % 64).toUInt8]
  else [(240 + n / 262144).toUInt8, (128 + n / 4096 % 64).toUInt8, (128 + n / 64 % 64).toUInt8, (128 + n % 64).toUInt8]

/-- The text that these octets write in UTF-8. ASCII, which is what nearly all texts are, is read at once. -/
def ofUtf8 (o : Octets) : String := if o.all (· < 128) then String.ofList (o.map Char.ofUInt8) else textOf o

instance : Packs String := ⟨utf8Of, ofUtf8⟩
instance {α β : Type} [Packs α] [Packs β] : Packs (α × β) := ⟨fun p => join [pack p.1, pack p.2], fun o => let l := partsOf o; (part l 0, part l 1)⟩

instance : Packs SbiNodeKind := packsIn [.nf, .scp, .sepp, .httpProxy] .nf
instance : Packs SbiRoute := packsIn [.direct, .indirect, .delegated] .direct
instance : Packs UriPlace := packsIn [.component, .arrayInQuery, .jsonAttribute, .headerParameter, .formBody] .component
def SbiDeed.all : List SbiDeed := [.discardsUnknown, .processesRest, .stopsWithError, .modifiesKnown, .modifiesUnknown, .skipsUnknown, .ignoresPatch, .waitsForFinal, .takesAsSuccess, .parsesContent, .takesAsFailure, .retriesAtLocation,
  .correctsAndResends, .goesToErrorHandling, .enforcesOverload, .ignoresTimerExtension, .evaluatesPurpose, .verifiesNetwork, .recognizesDuplicate, .answersFromState, .forgetsKey, .selectsAlternative, .usesRequestInfo, .reconcilesState]
instance : Packs SbiDeed := packsIn SbiDeed.all .discardsUnknown

instance : Packs SbiNode where
  pack n := join [pack n.kind, pack n.nfType, pack n.instanceId, pack n.fqdn, pack n.network, pack n.represents, pack n.detectsDuplicates, pack n.judged]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7⟩
instance : Packs SbiTarget where
  pack t := join [pack t.nfInstance, pack t.nfSet, pack t.serviceInstance, pack t.serviceSet]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs SbiSelection where
  pack s := join [pack s.chosen, pack s.reselected, pack s.used, pack s.readsSelectionInfo]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs SbiContext where
  pack c := join [pack c.uri, pack c.servedBy, pack c.guami, pack c.group]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs StatusUse where
  pack u := join [pack u.code, pack u.method, pack u.needed, pack u.query, pack u.otherBody, pack u.indirect]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩

/-- The number of a form, in one octet.
Differs: FiveG.Nas.session, that is a PDU session identity. -/
def form (n : Nat) : Octets := [n.toUInt8]
/-- The number of the form of a packed value. -/
def formOf (l : List Octets) : Nat := FiveG.Gtpu.valueOf (l.headD [])

instance : Packs SbiFact where
  pack
    | .communication r => join [form 0, pack r]
    | .selectionAtScp => join [form 1]
    | .callback o v => join [form 2, pack o, pack v]
    | .eventNotification => join [form 3]
    | .createsSubscription => join [form 4]
    | .givesCallback u => join [form 5, pack u]
    | .forSubscription e => join [form 6, pack e]
    | .factor p v => join [form 7, pack p, pack v]
    | .known t v => join [form 8, pack t, pack v]
    | .networkFromConfiguration => join [form 9]
    | .retryOf e => join [form 10, pack e]
    | .toAlternative => join [form 11]
    | .firstServerOverloaded b => join [form 12, pack b]
    | .updatesSeveral => join [form 13]
    | .exclusive => join [form 14]
    | .receiverKnowsNoRedundancy b => join [form 15, pack b]
    | .updatedBinding => join [form 16]
    | .excludes a b => join [form 17, pack a, pack b]
    | .tlsWithTargetHeader => join [form 18]
    | .fromCache => join [form 19]
    | .createdElsewhere => join [form 20]
    | .redirectsTo k => join [form 21, pack k]
    | .selected => join [form 22]
    | .selectionInTargetNetwork => join [form 23]
    | .overloaded => join [form 24]
    | .intermediate => join [form 25]
    | .sameContextAs e => join [form 26, pack e]
  unpack o := let l := partsOf o; match formOf l with
    | 0 => .communication (part l 1)
    | 1 => .selectionAtScp
    | 2 => .callback (part l 1) (part l 2)
    | 3 => .eventNotification
    | 4 => .createsSubscription
    | 5 => .givesCallback (part l 1)
    | 6 => .forSubscription (part l 1)
    | 7 => .factor (part l 1) (part l 2)
    | 8 => .known (part l 1) (part l 2)
    | 9 => .networkFromConfiguration
    | 10 => .retryOf (part l 1)
    | 11 => .toAlternative
    | 12 => .firstServerOverloaded (part l 1)
    | 13 => .updatesSeveral
    | 14 => .exclusive
    | 15 => .receiverKnowsNoRedundancy (part l 1)
    | 16 => .updatedBinding
    | 17 => .excludes (part l 1) (part l 2)
    | 18 => .tlsWithTargetHeader
    | 19 => .fromCache
    | 20 => .createdElsewhere
    | 21 => .redirectsTo (part l 1)
    | 22 => .selected
    | 23 => .selectionInTargetNetwork
    | 24 => .overloaded
    | 25 => .intermediate
    | _ => .sameContextAs (part l 1)

instance : Packs SbiFinding where
  pack
    | .methodUnknownToApi => join [form 0]
    | .noSuchResource => join [form 1]
    | .methodNotForResource s => join [form 2, pack s]
    | .notCompliant => join [form 3]
    | .unknownElements => join [form 4]
    | .unsupportedFormat => join [form 5]
    | .unsupportedPatch s => join [form 6, pack s]
    | .bothPatchDocuments s => join [form 7, pack s]
    | .patchHasUnknown b => join [form 8, pack b]
    | .tooLarge => join [form 9]
    | .alreadyExists u => join [form 10, pack u]
    | .loop => join [form 11]
    | .excessiveTraffic => join [form 12]
    | .unsupportedQuery n b => join [form 13, pack n, pack b]
    | .failure c i => join [form 14, pack c, pack i]
    | .noCodeApplies b => join [form 15, pack b]
    | .duplicate => join [form 16]
    | .wrongFixedPath => join [form 17]
  unpack o := let l := partsOf o; match formOf l with
    | 0 => .methodUnknownToApi
    | 1 => .noSuchResource
    | 2 => .methodNotForResource (part l 1)
    | 3 => .notCompliant
    | 4 => .unknownElements
    | 5 => .unsupportedFormat
    | 6 => .unsupportedPatch (part l 1)
    | 7 => .bothPatchDocuments (part l 1)
    | 8 => .patchHasUnknown (part l 1)
    | 9 => .tooLarge
    | 10 => .alreadyExists (part l 1)
    | 11 => .loop
    | 12 => .excessiveTraffic
    | 13 => .unsupportedQuery (part l 1) (part l 2)
    | 14 => .failure (part l 1) (part l 2)
    | 15 => .noCodeApplies (part l 1)
    | 16 => .duplicate
    | _ => .wrongFixedPath

instance : Packs SbiCapability where
  pack
    | .processesHeader n b => join [form 0, pack n, pack b]
    | .cacheDirective n => join [form 1, pack n]
    | .processesStatus u => join [form 2, pack u]
    | .processesDetails u => join [form 3, pack u]
    | .generatesStatus u => join [form 4, pack u]
    | .forwardsStatus n => join [form 5, pack n]
    | .handlesErrors b => join [form 7, pack b]
    | .serverPush => join [form 8]
    | .requestResponse => join [form 9]
    | .connectionsToPeer n => join [form 10, pack n]
    | .gracefulShutdown => join [form 11]
    | .testsConnection b => join [form 12, pack b]
    | .pingIsConfigurable => join [form 13]
    | .sendsNewOptional => join [form 14]
  unpack o := let l := partsOf o; match formOf l with
    | 0 => .processesHeader (part l 1) (part l 2)
    | 1 => .cacheDirective (part l 1)
    | 2 => .processesStatus (part l 1)
    | 3 => .processesDetails (part l 1)
    | 4 => .generatesStatus (part l 1)
    | 5 => .forwardsStatus (part l 1)
    | 7 => .handlesErrors (part l 1)
    | 8 => .serverPush
    | 9 => .requestResponse
    | 10 => .connectionsToPeer (part l 1)
    | 11 => .gracefulShutdown
    | 12 => .testsConnection (part l 1)
    | 13 => .pingIsConfigurable
    | _ => .sendsNewOptional

instance : Packs Http.Message where
  pack
    | .request r => join [form 0, pack r.method, pack r.path, pack r.query, pack r.headers, r.body]
    | .response r => join [form 1, pack r.status, pack r.headers, r.body]
  unpack o := let l := partsOf o; match formOf l with
    | 0 => .request ⟨part l 1, part l 2, part l 3, part l 4, l.getD 5 []⟩
    | _ => .response ⟨part l 1, part l 2, l.getD 3 []⟩
instance : Packs SbiMessage where
  pack m := join [pack m.exchange, pack m.message, pack m.facts, pack m.relays]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

def SbiAct.words : SbiAct → String
  | .configured _ => "SBI is configured"
  | .settled => "SBI settled"
  | .connects .. => "SBI connects"
  | .streamsExhausted _ => "SBI streams exhausted"
  | .goesAway .. => "SBI goes away"
  | .closes .. => "SBI closes"
  | .sendsPing _ => "SBI sends PING"
  | .receivesPing _ => "SBI receives PING"
  | .acknowledgesPing _ => "SBI acknowledges PING"
  | .connectionFails .. => "SBI connection fails"
  | .pushDisabled _ => "SBI push disabled"
  | .pushes _ => "SBI pushes"
  | .finds .. => "SBI finds"
  | .does .. => "SBI does"
  | .understands .. => "SBI understands"
  | .treatsAs .. => "SBI treats as"
  | .selects .. => "SBI selects"
  | .rebinds .. => "SBI rebinds"
  | .reselects .. => "SBI reselects"
  | .callbackPrefix .. => "SBI callback prefix"
  | .identifiesPeer .. => "SBI identifies peer"
  | .availableAgain _ => "SBI available again"
  | .allocatesGroup _ => "SBI allocates group"
  | .assumesInstance .. => "SBI assumes instance"
  | .requestsToken .. => "SBI requests token"
  | .notProcessed _ => "SBI not processed"
  | .limitsRetries _ => "SBI limits retries"
  | .serversOverloaded _ => "SBI servers overloaded"
  | .writes .. => "SBI writes URI"
  | .readsUri .. => "SBI reads URI"
  | .ranks .. => "SBI ranks"
  | .can .. => "SBI can"
  | .defines .. => "SBI defines header"

def SbiAct.data : SbiAct → Octets
  | .configured n => pack n
  | .settled => []
  | .connects c p v => join [pack c, pack p, pack v]
  | .streamsExhausted c | .sendsPing c | .receivesPing c | .acknowledgesPing c | .pushDisabled c | .pushes c | .notProcessed c => pack c
  | .goesAway c n | .closes c n | .ranks c n => join [pack c, pack n]
  | .connectionFails c b | .callbackPrefix c b => join [pack c, pack b]
  | .finds e f => join [pack e, pack f]
  | .does e d b => join [pack e, pack d, pack b]
  | .understands e t v => join [pack e, pack t, pack v]
  | .treatsAs e s b => join [pack e, pack s, pack b]
  | .selects e s => join [pack e, pack s]
  | .rebinds e c b => join [pack e, pack c, pack b]
  | .reselects e c w b => join [pack e, pack c, pack w, pack b]
  | .identifiesPeer e s | .requestsToken e s => join [pack e, pack s]
  | .availableAgain s | .allocatesGroup s => pack s
  | .assumesInstance e a b => join [pack e, pack a, pack b]
  | .limitsRetries n => pack n
  | .serversOverloaded b => pack b
  | .writes p m w => join [pack p, pack m, pack w]
  | .readsUri a b | .defines a b => join [pack a, pack b]
  | .can c b => join [pack c, pack b]

/-- An act with these words and this payload. `none`: they are not of this vocabulary. -/
def SbiAct.ofWords (words : String) (o : Octets) : Option SbiAct :=
  let l (_ : Unit) := partsOf o
  match words with
  | "SBI finds" => let l := l (); some (.finds (part l 0) (part l 1))
  | "SBI does" => let l := l (); some (.does (part l 0) (part l 1) (part l 2))
  | "SBI understands" => let l := l (); some (.understands (part l 0) (part l 1) (part l 2))
  | "SBI treats as" => let l := l (); some (.treatsAs (part l 0) (part l 1) (part l 2))
  | "SBI selects" => let l := l (); some (.selects (part l 0) (part l 1))
  | "SBI rebinds" => let l := l (); some (.rebinds (part l 0) (part l 1) (part l 2))
  | "SBI reselects" => let l := l (); some (.reselects (part l 0) (part l 1) (part l 2) (part l 3))
  | "SBI is configured" => some (.configured (unpack o))
  | "SBI settled" => some .settled
  | "SBI connects" => let l := l (); some (.connects (part l 0) (part l 1) (part l 2))
  | "SBI streams exhausted" => some (.streamsExhausted (unpack o))
  | "SBI goes away" => let l := l (); some (.goesAway (part l 0) (part l 1))
  | "SBI closes" => let l := l (); some (.closes (part l 0) (part l 1))
  | "SBI sends PING" => some (.sendsPing (unpack o))
  | "SBI receives PING" => some (.receivesPing (unpack o))
  | "SBI acknowledges PING" => some (.acknowledgesPing (unpack o))
  | "SBI connection fails" => let l := l (); some (.connectionFails (part l 0) (part l 1))
  | "SBI push disabled" => some (.pushDisabled (unpack o))
  | "SBI pushes" => some (.pushes (unpack o))
  | "SBI callback prefix" => let l := l (); some (.callbackPrefix (part l 0) (part l 1))
  | "SBI identifies peer" => let l := l (); some (.identifiesPeer (part l 0) (part l 1))
  | "SBI available again" => some (.availableAgain (unpack o))
  | "SBI allocates group" => some (.allocatesGroup (unpack o))
  | "SBI assumes instance" => let l := l (); some (.assumesInstance (part l 0) (part l 1) (part l 2))
  | "SBI requests token" => let l := l (); some (.requestsToken (part l 0) (part l 1))
  | "SBI not processed" => some (.notProcessed (unpack o))
  | "SBI limits retries" => some (.limitsRetries (unpack o))
  | "SBI servers overloaded" => some (.serversOverloaded (unpack o))
  | "SBI writes URI" => let l := l (); some (.writes (part l 0) (part l 1) (part l 2))
  | "SBI reads URI" => let l := l (); some (.readsUri (part l 0) (part l 1))
  | "SBI ranks" => let l := l (); some (.ranks (part l 0) (part l 1))
  | "SBI can" => let l := l (); some (.can (part l 0) (part l 1))
  | "SBI defines header" => let l := l (); some (.defines (part l 0) (part l 1))
  | _ => none

instance : Said SbiAct := ⟨SbiAct.words, SbiAct.data, SbiAct.ofWords⟩

/-- A message on its way between two nodes. -/
def travels (number time : Nat) (sender receiver : String) (m : SbiMessage) : Event := .packet ⟨number, time, "sbi", sender, receiver, pack m, none⟩
def asks (number time : Nat) (client server : String) (exchange : Nat) (r : Http.Request) (facts : List SbiFact := []) (relays : Option Nat := none) : Event := travels number time client server ⟨exchange, .request r, facts, relays⟩
def answers (number time : Nat) (server client : String) (exchange : Nat) (r : Http.Response) (facts : List SbiFact := []) (relays : Option Nat := none) : Event := travels number time server client ⟨exchange, .response r, facts, relays⟩

/-! What is said is read back as it was said. -/

example : ∀ a ∈ ([.configured { kind := .sepp, nfType := "SEPP", instanceId := "i", fqdn := "f", network := "123-45", represents := ["a", "b"], detectsDuplicates := true, judged := false }, .settled, .connects 1 "a:80" "2", .streamsExhausted 1, .goesAway 1 2, .closes 1 3,
    .sendsPing 1, .receivesPing 2, .acknowledgesPing 3, .connectionFails 1 true, .pushDisabled 1, .pushes 1, .understands 1 "é" ["a", ""], .treatsAs 1 400 true, .selects 1 ⟨⟨"a", "b", "c", "d"⟩, true, ["e"], false⟩, .rebinds 1 ⟨"a", ⟨"b", "", "", ""⟩, "c", "d"⟩ true,
    .reselects 1 "a" ["b"] true, .callbackPrefix 1 true, .identifiesPeer 1 "a", .availableAgain "a", .allocatesGroup "a", .assumesInstance 1 "a" "b", .requestsToken 1 "a", .notProcessed 1, .limitsRetries (some 3), .limitsRetries none, .serversOverloaded true,
    .writes .formBody ["a", "b"] "c", .readsUri "a" "b", .ranks 0 5, .defines "a" "b"] : List SbiAct), SbiAct.ofWords a.words a.data = some a := by decide +kernel
example : ∀ d ∈ SbiDeed.all, SbiAct.ofWords "SBI does" (SbiAct.does 7 d true).data = some (.does 7 d true) := by decide +kernel
example : ∀ f ∈ ([.communication .delegated, .selectionAtScp, .callback "a" 2, .eventNotification, .createsSubscription, .givesCallback "a", .forSubscription 1, .factor "a" "b", .known "a" "b", .networkFromConfiguration, .retryOf 1, .toAlternative, .firstServerOverloaded true,
    .updatesSeveral, .exclusive, .receiverKnowsNoRedundancy true, .updatedBinding, .excludes "a" "b", .tlsWithTargetHeader, .fromCache, .createdElsewhere, .redirectsTo .sepp, .selected, .selectionInTargetNetwork, .overloaded, .intermediate, .sameContextAs 3] : List SbiFact), (unpack (pack f) : SbiFact) = f := by decide +kernel
example : ∀ f ∈ ([.methodUnknownToApi, .noSuchResource, .methodNotForResource ["a"], .notCompliant, .unknownElements, .unsupportedFormat, .unsupportedPatch ["a"], .bothPatchDocuments "a", .patchHasUnknown true, .tooLarge, .alreadyExists "a", .loop, .excessiveTraffic, .unsupportedQuery ["a"] true,
    .failure "a" ["b"], .noCodeApplies true, .duplicate, .wrongFixedPath] : List SbiFinding), (unpack (pack f) : SbiFinding) = f := by decide +kernel
example : ∀ c ∈ ([.processesHeader "a" true, .cacheDirective "a", .processesStatus ⟨414, "GET", true, true, true, true⟩, .processesDetails ⟨1, "a", false, false, false, false⟩, .generatesStatus ⟨1, "a", false, false, false, false⟩, .forwardsStatus 5, .handlesErrors true, .serverPush,
    .requestResponse, .connectionsToPeer 2, .gracefulShutdown, .testsConnection true, .pingIsConfigurable, .sendsNewOptional] : List SbiCapability), (unpack (pack c) : SbiCapability) = c := by decide +kernel
example : (unpack (pack (Http.Message.request ⟨"GET", ["a", ""], some "q", [("h", "v")], [1, 2]⟩)) : Http.Message) = .request ⟨"GET", ["a", ""], some "q", [("h", "v")], [1, 2]⟩ := by decide +kernel
example : (unpack (pack (Http.Message.response ⟨200, [("h", "v")], [1, 2]⟩)) : Http.Message) = .response ⟨200, [("h", "v")], [1, 2]⟩ := by decide +kernel

end FiveG.Sbi
