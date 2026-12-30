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
* `connects`: opens a connection, or replaces the one that has this number at the same node. If a new connection to this peer was due, it no longer is. `streamsExhausted`: the connection has no stream left, and a new one to the same peer is due. `shutsDownGracefully`: says nothing more than itself. `closes`: the connection is gone; one that was exhausted no longer counts for its peer.
* `receivesPing`: an acknowledgement is due on this connection. `acknowledgesPing`: one of those due is no longer due. `sendsPing`: the last PING of the connection is this one.
* `notProcessed`: a retry of this exchange is due. It no longer is when a request says that it is `retryOf` it.
* `allocatesGroup`: the group identifier is taken, for ever.
* `limitsRetries`: replaces the limit of this node.
* `settled`: whatever was due at this node is no longer waited for. Nothing else changes.
* No other act changes anything: a decision (`chooses`), what a node `supports`, what it applies, reduces or gives a priority to say only what happens then, and nothing of it is remembered. A circumstance holds for the act or the message with which it is written, and for no other.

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

/-! ## Circumstances -/

/-- A circumstance that a node knows when it takes a decision or sends a message.
From: 29.500 6.1, 29.500 6.2, 29.500 6.3, 29.500 6.4, 29.500 6.5, 29.500 6.6, 29.500 6.7, 29.500 6.8, 29.500 6.9, 29.500 6.11, 29.500 6.13, 29.500 6.10, 29.500 6.12 -/
inductive SbiCondition where
  /-- The node is a network function of the control plane. -/
  | controlPlaneFunction
  /-- It is about what a service contains and depends on. -/
  | aspectSelfContained
  /-- It is about an action on one service. -/
  | aspectActedUpon
  /-- It is about the management of one service, for example to scale or heal it. -/
  | aspectManaged
  /-- The request had an NF Service Advertisement URI. -/
  | advertisedUriReceived
  /-- The policy of the operator allows it. -/
  | operatorPolicyAllows
  /-- The consumer expects that the producer may later consume services that it provides itself. -/
  | expectsPeerToConsume
  /-- Both ends are in the same PLMN. -/
  | insidePlmn
  /-- The security of the network is provided by other means than TLS. -/
  | protectedByOtherMeans
  /-- A cache of the node satisfies the request. -/
  | satisfiedByCache
  /-- A proxy is applicable for the target URI. -/
  | proxyApplicable
  /-- The request is a server-wide OPTIONS request. -/
  | serverWideOptions
  /-- TLS protects what passes between the SEPP and the NFs of its PLMN. -/
  | tlsWithNfs
  /-- Telescopic FQDNs and the 3gpp-Sbi-Target-apiRoot header are used at the same time in the PLMN of the SEPP. -/
  | bothMethodsInUse
  /-- The URI is in a response from the remote PLMN whose request had 3gpp-Sbi-Target-apiRoot. -/
  | inResponseToTargetApiRoot
  /-- The URI is in a request from the remote PLMN, and the policy of the SEPP for this target URI is to use 3gpp-Sbi-Target-apiRoot. -/
  | policyPrefersTargetApiRoot
  /-- TLS wildcard certificates and telescopic FQDNs are used between the SEPP and the NFs of its PLMN. -/
  | telescopicFqdnInUse
  /-- The 3gpp-Sbi-Target-apiRoot header is used between the SEPP and the NFs of its PLMN. -/
  | targetApiRootInUse
  /-- The name is the FQDN of the target NF service. -/
  | isFqdnOfTargetService
  /-- The name is the authority of a callback URI. -/
  | isAuthorityOfCallbackUri
  /-- The name is the authority of a link relation URI. -/
  | isAuthorityOfLinkRelation
  /-- The resource is in the HPLMN, the SEPP in the VPLMN. -/
  | hplmnResourceAtVplmnSepp
  /-- The resource is in the VPLMN, the SEPP in the HPLMN. -/
  | vplmnResourceAtHplmnSepp
  /-- The request URI has a telescopic FQDN. -/
  | requestHasTelescopicFqdn
  /-- The request has 3gpp-Sbi-Target-apiRoot. -/
  | requestHasTargetApiRoot
  /-- TLS security is negotiated between the SEPPs. -/
  | tlsBetweenSepps
  /-- PRINS security is negotiated between the SEPPs. -/
  | prinsBetweenSepps
  /-- Both SEPPs indicated the support of 3gpp-Sbi-Target-apiRoot when they negotiated. -/
  | bothSeppsSupportTargetApiRoot
  /-- The configuration of the node says that it communicates indirectly, through an SCP; false: it says that it communicates directly. -/
  | configuredForIndirect
  /-- The node uses a service of another network function. -/
  | usesOtherFunction
  /-- The node offers services. -/
  | offersServices
  /-- An NF service is being defined. -/
  | definesService
  /-- The request creates a resource that is associated to the NF service consumer or represents it. -/
  | createsConsumerResource
  /-- The GET request is for resources associated to the NF service consumer. -/
  | readsConsumerResource
  /-- The request invokes the custom operation, or the notification, by which an API without resources negotiates features. -/
  | negotiatesFeatures
  /-- The API definition supports the attribute with the supported features in the response to this GET request. -/
  | apiReturnsFeatures
  /-- The request asks the NRF for an OAuth 2.0 access token. -/
  | accessTokenRequest
  /-- The producer rejects the request because it has no access token. -/
  | refusedForMissingToken
  /-- The producer rejects the request because its access token is invalid, for example expired or malformed. -/
  | refusedForInvalidToken
  /-- The producer rejects the request because its access token does not have the scopes required. -/
  | refusedForMissingScope
  /-- The access token is invalid because claims are missing. -/
  | tokenClaimsMissing
  /-- The access token is invalid because claims do not match. -/
  | tokenClaimsMismatch
  /-- The access token of the request has not been used before. -/
  | usesNewToken
  /-- A client credentials assertion is used to authenticate the consumer. -/
  | assertionUsed
  /-- The node, a DCCF or an NWDAF containing MTLF, requests data or a model for a source NF whose client credentials assertion it received. -/
  | sourceMustBeAuthorized
  /-- The priority of the response has to be different from that of the request. -/
  | responseNeedsOtherPriority
  /-- Circumstances are exceptional, for example a roaming partner has set the priority. -/
  | exceptionalCircumstances
  /-- Specific content encodings, such as gzip, are supported in requests for the target resource. -/
  | encodingsSupportedInRequests
  /-- The consumer supports content encodings, such as gzip, in the response. -/
  | encodingsSupportedInResponses
  /-- The request has a content encoding that the producer does not support. -/
  | encodingNotSupported
  /-- The node uses the detection of late requests with this peer. -/
  | usesLateDetection
  /-- The node supports 3gpp-Sbi-Correlation-Info, and the policy of the operator has it used. -/
  | correlationIsConfigured
  /-- The producer undergoes an overload and has to reject requests. -/
  | rejectsForOverload
  /-- The producer is overloaded, or close to it, and mitigates this. -/
  | mitigatesOverload
  /-- Consumers send excessive traffic, which may lead to an overload or increase it. -/
  | clientSendsTooMuch
  /-- The node decides to send requests to another server, or HTTP/2 end point, SCP or SEPP, that is less loaded. -/
  | sendsToLessLoaded
  /-- The node knows the load of this other one. -/
  | loadOfAlternativeKnown
  /-- The producer cannot fulfil the request because it received 503 or 429 from another producer. -/
  | upstreamIsOverloaded
  /-- The node is a V-SMF or an I-SMF between the AMF and the H-SMF or SMF. -/
  | betweenAmfAndSmf
  /-- The consumer subscribes to notifications of the producer. -/
  | subscribesToNotifications
  /-- The producer delivers notifications to the consumer. -/
  | deliversNotifications
  /-- The producer receives a subscription. -/
  | receivesSubscription
  /-- The consumer receives notifications. -/
  | receivesNotifications
  /-- Nothing passes between the two, or only on another service or API, before the notification. -/
  | standaloneNotification
  /-- The message goes by direct communication. -/
  | directCommunication
  /-- The authority of the callback URI contains an FQDN. -/
  | callbackAuthorityIsFqdn
  /-- The subscription is made through an intermediate NF. -/
  | viaIntermediateNf
  /-- The node received 3gpp-Sbi-Consumer-Info. -/
  | consumerInfoReceived
  /-- The target NF sends the notification directly to the consumer that is behind the intermediate NF. -/
  | notifiesConsumerDirectly
  /-- The 3gpp-Sbi-Consumer-Info received has callback roots for use inside a PLMN and between PLMNs. -/
  | callbackRootsReceived
  /-- The node is the intermediate NF. -/
  | isIntermediateNf
  /-- The node is the target AMF of an inter-AMF mobility, and received the information from the source AMF. -/
  | isTargetAmf
  /-- The callback URI received is the one for use between PLMNs. -/
  | callbackIsInterPlmn
  /-- The target NF is in the HPLMN; false: it is in the VPLMN. -/
  | targetInHplmn
  /-- The intermediate NF expects notifications for itself from the target NF. -/
  | expectsNotificationsFromTarget
  /-- The UE moves from this AMF to a target AMF. -/
  | interAmfMobility
  /-- The API specifies something else. -/
  | apiSaysOtherwise
  /-- It is about load control with the 3gpp-Sbi-Lci header (LC-H). -/
  | loadControl
  /-- It is about overload control with the 3gpp-Sbi-Oci header (OLC-H). -/
  | overloadControl
  /-- The node supports LC-H, or OLC-H, the one that it is about. -/
  | supportsFeature
  /-- The conditions to generate load control information are met, or the overload threshold of the node is reached. -/
  | sendingConditionsMet
  /-- The peer supports the feature. -/
  | peerSupportsFeature
  /-- The NRF gave the load or the capacity of the candidates. -/
  | nrfGaveLoadOrCapacity
  /-- The load is that of candidate NF service producers, from the NRF or from themselves. -/
  | aboutCandidateProducers
  /-- The load is that of the SCPs or SEPPs that can be the next hop. -/
  | aboutNextHops
  /-- The message goes to the next hop NF or SCP in the same PLMN. -/
  | toSamePlmnNextHop
  /-- The message goes to the peer SEPP. -/
  | toPeerSepp
  /-- There is new or updated control information. -/
  | infoIsNewOrChanged
  /-- The receiver does not have the present value. -/
  | notYetConveyed
  /-- It is time to convey it again. -/
  | periodElapsed
  /-- The period of validity at the receiver has to restart. -/
  | validityToRestart
  /-- The node received information with different scopes, in one message or several. -/
  | severalScopesReceived
  /-- These scopes overlap, such as that of an instance and that of its set, or that of an SMF and that of an S-NSSAI and DNN. -/
  | overlappingScopes
  /-- An SMF applies load or overload control by S-NSSAI and DNN. -/
  | controlBySlice
  /-- The message has overload information for S-NSSAIs and DNNs. -/
  | sliceInfoSent
  /-- Overload information is also applicable to the whole SMF instance, service instance or set. -/
  | wholeLevelIsOverloaded
  /-- The node has stored information for this scope. -/
  | storedForSameScope
  /-- The node has stored information for an S-NSSAI and DNN of the SMF that is the scope. -/
  | storedForSliceOfScope
  /-- The Timestamp of the information received is more recent than that of the stored one; false: it is the same or older. -/
  | moreRecent
  /-- The sender changes something in the overload control information. -/
  | modifiesInfo
  /-- The sender wants to extend the period of validity. -/
  | extendsValidity
  /-- The Overload-Reduction-Metric received is 0. -/
  | reductionIsZero
  /-- The message received from a peer known as overloaded has no 3gpp-Sbi-Oci. -/
  | messageWithoutInfo
  /-- The node selects an SMF service instance for an S-NSSAI and DNN. -/
  | selectsSmfForSlice
  /-- Overload information is available for this S-NSSAI and DNN. -/
  | sliceInfoAvailable
  /-- The producer that it selected supports LC-H. -/
  | selectedProducerSupportsLcH
  /-- An NF service consumer asked for the reduction, as consumer. -/
  | instructedByConsumer
  /-- The node enforces overload control. -/
  | enforcesOverloadControl
  /-- Overload control rests on the status codes of responses. -/
  | byStatusCodes
  /-- Overload control rests on overload control information. -/
  | byOverloadInfo
  /-- It does so by rejecting or throttling a part of the requests itself. -/
  | byRejecting
  /-- It does so by sending a part of the requests to an alternative. -/
  | byDiverting
  /-- Requests can go to an alternative that is not overloaded. -/
  | diversionPossible
  /-- The request is for a priority user or service, such as MPS. -/
  | priorityUser
  /-- The request is for an emergency service. -/
  | emergencyService
  /-- The requirements of the region or the policy of the operator give this protection. -/
  | regulationOrPolicyProtectsIt
  /-- The reduction can be reached without throttling priority requests. -/
  | otherRequestsSuffice
  /-- The node received an overload reduction that is not null and still valid. -/
  | overloadReported
  /-- The other entity belongs to the scope that is overloaded. -/
  | toSameScope
  /-- The node throttled the request instead of sending it. -/
  | requestThrottled
  /-- The message is a response. -/
  | messageIsResponse
  /-- The overload information received has Extend-Registration-Timer with the value true, and the node, such as an I-CSCF or an S-CSCF, handles it. -/
  | timerExtensionAccepted
  /-- The Period-of-Validity of this information is running. -/
  | withinPeriodOfValidity
  /-- The node is overloaded and asks its peers for a reduction. -/
  | sentOverloadInfo
  /-- The node registers with the NRF by NFRegister, or updates its registration by NFUpdate. -/
  | registersAtNrf
  /-- The NRF answers the NFDiscover request of a consumer. -/
  | answersDiscovery
  /-- The producer found supports the feature. -/
  | producerSupportsFeature
  /-- The NRF has the capacity or the load of the producer found. -/
  | hasLoadOrCapacity
  /-- The node exchanges messages with a peer over a connection. -/
  | hasConnectionToPeer
  /-- The node stores its contexts outside of itself, as unstructured data in the UDSF or, for a UDM, a PCF or an NEF, as its own structured data in the UDR. -/
  | contextsStoredOutside
  /-- The instances are interchangeable because they share the same context data. -/
  | instancesShareContexts
  /-- The AMF gave the name of the AMF service to which the notifications go. -/
  | serviceNamedForNotifications
  /-- The peer is an AMF. -/
  | peerIsAmf
  /-- The peer belongs to an NF set, an NF service set or an AMF set. -/
  | peerBelongsToSet
  /-- The peer is an AMF that has a backup AMF. -/
  | peerHasBackupAmf
  /-- 3gpp-Sbi-Nrf-Uri-Callback was received with the subscription. -/
  | callbackNrfUriReceived
  /-- The node reselects or replaces an NF service consumer; false: an NF service producer. -/
  | consumerHasChanged
  /-- The node sends the notifications to another AMF of the set or to the backup AMF. -/
  | sendsToOtherAmf
  /-- The AMF sent an AMFStatusChange notification. -/
  | statusChangeNotified
  /-- An error or a 3xx redirection was received, from the old peer or from a new one selected. -/
  | errorReceived
  /-- The link failed, for example the peer does not respond. -/
  | linkFailed
  /-- The NRF notified that the peer has deregistered. -/
  | deregistrationNotified
  /-- A request had an updated binding whose entity at the binding level is another one. -/
  | bindingLevelEntityChanged
  /-- Another instance has taken the contexts of the node over. -/
  | hasBeenReplaced
  /-- The node is aware that the peer has changed. -/
  | awareOfPeerChange
  /-- The new peer is known. -/
  | newPeerKnown
  /-- The peer chosen is an AMF of the AMF set, or the backup AMF received earlier. -/
  | chosenWithinSetOrBackup
  /-- Binding information is available. -/
  | bindingInfoAvailable
  /-- The node supports the binding mechanism. -/
  | supportsBinding
  /-- The notification comes from a default notification subscription. -/
  | defaultNotification
  /-- The node replaces the authority of the notification URI. -/
  | replacesAuthority
  /-- The port number and the callback URI prefix of the new consumer are available. -/
  | newPortAndPrefixAvailable
  /-- The node has made the new URI. -/
  | uriReplaced
  /-- The node is one of the instances of the set. -/
  | memberOfSet
  /-- A notification arrives whose URI was made for this node from that of another instance. -/
  | notificationForPeer
  /-- An update arrives for a resource whose URI was made for this node from that of another instance. -/
  | resourceUpdateForPeer
  /-- An update of a resource of the service arrives. -/
  | updateOfResource
  /-- A notification of the service arrives. -/
  | notificationOfService
  /-- The node is the new instance that has taken the contexts over. -/
  | tookContextsOver
  /-- The UE moved to this AMF from an AMF of another AMF set. -/
  | comesFromOtherAmfSet
  /-- The node supports the handling of notifications whose URI was rewritten for it. -/
  | handlesRewrittenUri
  /-- The subscription is explicit; false: it is implicit. -/
  | explicitSubscription
  /-- The node answers a request to establish a service. -/
  | establishesService
  /-- The message is a service request. -/
  | sendsServiceRequest
  /-- The message is the response to a notification. -/
  | sendsNotificationResponse
  /-- The message is a notification or callback request. -/
  | sendsNotificationRequest
  /-- 3gpp-Sbi-Binding-Indication-Notify-Restricted was received and restricts this callback URI. -/
  | notificationBindingRestricted
  /-- A service request arrives that is related to the resource. -/
  | requestForResource
  /-- The SCP detects that the target of the request is not available. -/
  | targetUnavailable
  /-- The request has a Routing Binding Indication or 3gpp-Sbi-Discovery headers. -/
  | selectionInfoProvided
  /-- The change of the API is not backward compatible. -/
  | nonBackwardCompatibleChange
  /-- The change of the API introduces a new mandatory feature. -/
  | newMandatoryFeature
  /-- The API defines resources; false: it has only custom operations without resources, or notifications without subscription. -/
  | apiDefinesResources
  /-- The resource is associated to the NF service consumer or represents it. -/
  | representsConsumer
  /-- Feature negotiation is desired for the API. -/
  | negotiationDesired
  /-- The node answers a GET request. -/
  | answersGet
  /-- The feature to which the element, the value or the procedure relates is supported. -/
  | featureSupported
  /-- The attribute, the enumerated value or the procedure is marked as related to a feature. -/
  | relatesToFeature
  /-- It is about a subordinate resource of the one for which the features were negotiated. -/
  | subordinateResource
  /-- It is about a custom operation related to one of these resources. -/
  | customOperationOfResource
  /-- It is about a notification for which one of these resources is the subscription. -/
  | notificationOfSubscription
  /-- The API has no resource, and it is about a later custom operation or notification. -/
  | laterOperationOfTheApi
  /-- The consumer registered in the NRF the features that it supports for the default notification subscription. -/
  | consumerFeaturesInNrf
  /-- The API requires the features in the notification. -/
  | apiAsksForFeaturesInNotification
  /-- The message has an attribute or a value that the node does not know. -/
  | unknownElementReceived
  /-- A new negotiation has given another result. -/
  | newNegotiationResult
  /-- The node registers the features that it supports as a producer. -/
  | registersService
  /-- The node registers the features that it supports as a consumer, in a default notification subscription of its profile. -/
  | registersDefaultSubscription
  /-- A specification defines an information element of the 5GC APIs. -/
  | definesInformationElement
  /-- The OpenAPI file of the first release that has the API is frozen. -/
  | apiIsFrozen
  /-- A new version of the API adds a query parameter, or new functionality that needs one. -/
  | addsQueryParameter
  /-- A new version of the API adds several query parameters. -/
  | addsSeveralQueryParameters
  /-- The consumer wants to use a query parameter that was added in a new version of the API. -/
  | wantsNewQueryParameter
  /-- The support of the parameter can be determined by feature negotiation. -/
  | supportCanBeKnown
  /-- The GET request had such a parameter, and the consumer did not know whether the producer supports it. -/
  | usedParameterOfUnknownSupport
  /-- The response has the SupportedFeatures attribute. -/
  | featuresReturned
  /-- Ignoring the parameter causes a backward compatibility problem with producers of an earlier version. -/
  | parameterBreaksOldProducers
  /-- The consumer knows that the producer supports the parameter. -/
  | supportKnown
  /-- The service operation has request and response semantics. -/
  | requestResponseOperation
  /-- The service operation is a subscribe or an unsubscribe operation. -/
  | subscribeOrUnsubscribe
  /-- The service operation is a notify operation. -/
  | notifyOperation
  /-- The local configuration provides for it. -/
  | localConfigurationAllows
  /-- An access token is requested for an NF service. -/
  | tokenRequested
  /-- The request received has an OAuth 2.0 access token. -/
  | tokenReceived
  /-- The operation on the resource requires a specific authorization. -/
  | operationNeedsOwnScope
  /-- Additional scopes might be required for the service operation. -/
  | moreScopesMightBeNeeded
  /-- The message goes across PLMNs between SEPPs. -/
  | messageBetweenSepps
  /-- The capability negotiation and the parameters exchanged between the SEPPs lead to JOSE protection. -/
  | joseNegotiated
  /-- The request goes by indirect communication. -/
  | indirectCommunication
  /-- The request received has a client credentials assertion. -/
  | assertionReceived
  /-- The DCCF has a subscription at the producer for the data that the source NF asks for. -/
  | subscriptionAlreadyExists
  /-- This subscription already satisfies the requirements of the new source NF. -/
  | subscriptionFitsSource
  /-- The producer accepted the PATCH or PUT request that the DCCF sent for the source NF. -/
  | requestAccepted
  /-- The consumer received 401 or 403 with a WWW-Authenticate header whose scheme is Bearer. -/
  | refusedWithBearerChallenge
  /-- The node sets or evaluates the priority of messages. -/
  | usesMessagePriority
  /-- A HEADERS or PRIORITY frame received has stream priority information. -/
  | streamPriorityReceived
  /-- The priorities of the messages of an HTTP/2 administrative domain are being defined. -/
  | definesPriorities
  /-- It is about the Multimedia Priority Service or the Mission Critical Service. -/
  | mpsOrMcx
  /-- An RRC establishment cause associated with a priority service was received. -/
  | priorityEstablishmentCause
  /-- The UE has a priority subscription in the UDM or UDR. -/
  | prioritySubscription
  /-- The application that sends the message knows its own priority, such as an ARP, 5QI or MPS priority level. -/
  | ownPriorityKnown
  /-- The client sends requests. -/
  | sendsRequests
  /-- The client also uses the stream priority of HTTP/2. -/
  | usesStreamPriority
  /-- The client received a response. -/
  | responseReceived
  /-- The server received a request. -/
  | requestReceived
  /-- The node decides which messages to throttle because of overload. -/
  | throttlesForOverload
  /-- The node is the HTTP server. -/
  | actsAsServer
  /-- The message that it relays is a request. -/
  | relaysRequest
  /-- The message that it relays is a response. -/
  | relaysResponse
  /-- The node marks its messages with a DSCP. -/
  | marksWithDscp
  /-- The node wants to know which communication options, such as content encodings, the peer supports. -/
  | wantsToKnowEncodings
  /-- The node received Accept-Encoding from the peer. -/
  | acceptEncodingReceived
  /-- The subscription request had 3gpp-Sbi-Notif-Accepted-Encoding. -/
  | notifEncodingReceived
  /-- The node uses the detection of late requests with this peer. -/
  | detectsLateRequests
  /-- The request received has 3gpp-Sbi-Sender-Timestamp and 3gpp-Sbi-Max-Rsp-Time. -/
  | timesReceived
  /-- The node is still processing the request, for example it has just received the response of an upstream NF service. -/
  | processingContinues
  /-- The request is known to have timed out at the client. -/
  | timedOutAtClient
  /-- The node rejected or dropped the request because it had timed out. -/
  | refusedForTimeout
  /-- It had created resources at an upstream entity for the request. -/
  | upstreamResourcesCreated
  /-- The node supports 3gpp-Sbi-Correlation-Info. -/
  | supportsCorrelation
  /-- The request that creates the subscription has a UE identifier in 3gpp-Sbi-Correlation-Info. -/
  | ueIdentifierReceived
  /-- The node chooses the UE identifier to include. -/
  | choosesUeIdentifier
  /-- The request received has 3gpp-Sbi-Correlation-Info. -/
  | correlationInfoReceived
  /-- To select or reselect the target of this request, the SCP sends an NF discovery request to the NRF. -/
  | initiatesDiscovery
  /-- The SCP has reselected an alternative NF and sends it the request. -/
  | sendsToAlternative
  /-- The NF knows the SCP, for example one that is deployed as an independent unit; false: it does not, as with a service mesh. -/
  | scpKnown
  /-- The NF is configured with a deployment-specific prefix of the SCP. -/
  | scpPrefixConfigured
  /-- The NF and its SCP are co-located. -/
  | colocatedWithScp
  /-- The communication is indirect with delegated discovery; false: it is indirect without delegated discovery. -/
  | delegatedDiscovery
  /-- TLS is used between the NF and the SCP, or between two SCPs. -/
  | tlsWithScp
  /-- The client has received information on whether the callback URI has a deployment-specific string. -/
  | callbackPrefixReceived
  /-- The sender does not know the target URI. -/
  | targetUnknown
  /-- The client may cache the response to this request, for example a GET. -/
  | responseMayBeCached
  /-- The request received has the pseudo target URI for default subscriptions in its path. -/
  | pseudoTargetReceived
  /-- The SCP leaves the discovery and selection of the target to the next hop SCP. -/
  | delegatesToNextScp
  /-- Delegated discovery is used and the SCP has not performed it yet, or the consumer has selected only an NF set or an NF service set; false: delegated discovery is not used, or the SCP has already performed it. -/
  | targetNotYetSelected
  /-- The SCP sends the request to a next hop SCP. -/
  | addressesNextScp
  /-- The SCP invokes the NF discovery of the NRF to select the target of a request. -/
  | initiatesTargetDiscovery
  /-- The request received has 3gpp-Sbi-Nrf-Uri. -/
  | indicatedNrfReceived
  /-- The request received has 3gpp-Sbi-Discovery headers that the SCP does not support. -/
  | unsupportedFactorReceived
  /-- The node rejects the request. -/
  | rejectsTheRequest
  /-- The target of the request has to be selected or reselected: the request has no apiRoot of a selected instance, or another instance has to be taken. -/
  | selectionRequired
  /-- The request received has 3gpp-Sbi-Discovery-preferred-api-versions. -/
  | preferredVersionsReceived
  /-- The sender delegates the reselection of the target to the SCP. -/
  | delegatesReselection
  /-- The request targets an existing resource context. -/
  | targetsExistingContext
  /-- The consumer has selected a target NF set or NF service set. -/
  | setSelected
  /-- The consumer has selected an NF set or an NF service set, and no instance. -/
  | onlySetSelected
  /-- If the target cannot be reached, the sender reselects itself; false: it leaves this to the SCP. -/
  | reselectsItself
  /-- The request creates a resource that requires specific features to be supported by the producer. -/
  | needsProducerFeatures
  /-- The SCP changed the target URI when it forwarded the request. -/
  | targetUriChanged
  /-- Another NF service consumer has been reselected for the notification. -/
  | peerReselected
  /-- The request received has 3gpp-Sbi-Callback. -/
  | callbackHeaderReceived
  /-- The SCP finds no NF profile that matches the major version of the request URI. -/
  | noProfileForVersion
  /-- No producer that supports the required features can be discovered. -/
  | noProducerWithFeatures
  /-- The NRF answered the discovery with 200 and no producer that matches the query parameters. -/
  | noProducerFound
  /-- The NRF is not reachable. -/
  | nrfNotReachable
  /-- The NRF rejected the discovery request with a 5xx code or 429. -/
  | nrfFailedDiscovery
  /-- The NRF rejected the discovery request with a 4xx code other than 429. -/
  | nrfRejectedDiscovery
  /-- Neither the target NF nor an alternative that the SCP tried to select is reachable. -/
  | noTargetReachable
  /-- The request of an NF has "encBlockIndex", which 33.501 5.9.3.2 does not allow. -/
  | encBlockIndexReceived
  /-- The request received, to be forwarded to a next hop SCP, has 3gpp-Sbi-Max-Forward-Hops with the value 0. -/
  | hopsExhausted
  /-- Loop detection with the Via header is enabled, and the request received has "SCP-" and the FQDN of this SCP in Via. -/
  | ownNameInVia
  /-- The SCP cannot request the access token because the request lacks information, or the NRF refused it with 403 and the cause MISSING_PARAMETER. -/
  | tokenInfoMissing
  /-- The NRF rejected the access token request for another cause than MISSING_PARAMETER. -/
  | nrfRefusedToken
  /-- The NRF gave an access token that does not grant all the scopes that the request requires. -/
  | tokenLacksScopes
  /-- Message Forwarding Depth Control is enabled. -/
  | depthControlEnabled
  /-- Loop detection through the Via header is enabled. -/
  | loopDetectionEnabled
  /-- An error response was received that has 3gpp-Sbi-Response-Info with no-retry set to true. -/
  | noRetryReceived
  /-- The request was rejected because of insufficient resources. -/
  | rejectedForResources
  /-- An error response was received that has 3gpp-Sbi-Response-Info with request-retransmitted. -/
  | retransmissionInfoReceived
  /-- The Server header of an error response is set to the next hop SCP or SEPP. -/
  | serverNamesNextHop
  /-- The Server header of an error response is set to the HTTP server. -/
  | serverNamesHttpServer
  /-- The Via header of an error response is set to the next hop SCP or SEPP. -/
  | viaNamesNextHop
  /-- The response redirects the request to another target NF service instance. -/
  | redirectsToOtherTarget
  /-- The new target is in another NF instance; false: it is another NF service instance of the same NF instance. -/
  | otherNfInstance
  /-- A 307 or 308 response redirects the request to another target NF service instance. -/
  | redirectedToOtherTarget
  /-- The Location header of the 3xx response received has another path than the request that was sent to the server. -/
  | pathOfLocationDiffers
  /-- A 307 or 308 response has the cause SCP_REDIRECTION or SEPP_REDIRECTION. -/
  | redirectedToOtherRelay
  /-- The client sends the request again, through the SCP or SEPP that the response indicates. -/
  | resendsTheRequest
  /-- The node has an access token that is valid for the request, received in a previous service response. -/
  | validTokenAvailable
  /-- The scope of the token matches the request. -/
  | scopeMatches
  /-- Of the scopes that the request requires, the token has the service-level scope and not the resource or operation-level one. -/
  | serviceScopeMatches
  /-- The audience of the token matches: the NF type or the NF instance ID of the producer. -/
  | audienceMatches
  /-- Each of NF set ID, S-NSSAI, NSI and PLMN ID that the token contains matches the producer. -/
  | restrictionsMatch
  /-- The access token has expired. -/
  | tokenExpired
  /-- The access token in the request has a matching service-level scope only. -/
  | tokenHasServiceScopeOnly
  /-- The access token in the request is for one NF instance. -/
  | tokenIsInstanceSpecific
  /-- The SCP may have to select or reselect the producer instance for this request. -/
  | reselectionMayApply
  /-- The consumer serves a PLMN that has more than one PLMN ID, or supports several SNPN IDs. -/
  | servesSeveralNetworks
  /-- The request received has 3gpp-Sbi-Access-Scope. -/
  | accessScopeReceived
  /-- The request received has 3gpp-Sbi-Other-Access-Scopes. -/
  | otherScopesReceived
  /-- A new access token is required for the request. -/
  | newTokenRequired
  /-- The SCP has in its cache a granted access token that matches the request. -/
  | matchingTokenCached
  /-- 3gpp-Sbi-Access-Scope has several scopes, and the access token of the request matches only a part of them. -/
  | tokenHasPartOfScopes
  /-- The producer requires a scope that the access token does not grant, by its NF profile. -/
  | producerRequiresMissingScope
  /-- The profile of the producer does not allow a token for all the scopes requested. -/
  | someScopesNotAllowed
  /-- The request for a token cannot be authorized for other reasons. -/
  | notAuthorizedOtherwise
  /-- The NRF grants an access token restricted to the allowed scope. -/
  | grantsRestrictedToken
  /-- A scope of 3gpp-Sbi-Other-Access-Scopes was not granted. -/
  | otherScopeNotGranted
  /-- All the scopes that the request requires are authorized. -/
  | requiredScopesGranted
  /-- A service response was received that has 3gpp-Sbi-Access-Token. -/
  | accessTokenHeaderReceived
  /-- The SCP had sent the request with the access token of the consumer. -/
  | sentTokenOfConsumer
  /-- The SCP had sent the request with an access token that it had cached or obtained from the NRF. -/
  | sentOwnToken
  /-- The SCP had sent the request without access token. -/
  | sentNoToken
  /-- The SCP repeats the request with a new access token. -/
  | repeatsTheRequest
  /-- The repeated request failed. -/
  | repeatFailed
  /-- The node requests a new access token after an error response that refused the old one. -/
  | requestsNewToken
  /-- The request goes from one PLMN or SNPN to another. -/
  | betweenPlmns
  /-- A target NF instance has been selected in the source PLMN. -/
  | targetSelected
  /-- The node is in the target PLMN. -/
  | inTargetPlmn
  /-- The request has the address of the target NF instance, in 3gpp-Sbi-Target-apiRoot or as a telescopic FQDN. -/
  | addressOfTargetGiven
  /-- The SEPP received the request from the peer SEPP. -/
  | receivedFromPeerSepp
  /-- The SCP that 3gpp-Sbi-Scp-apiRoot indicates is not reachable. -/
  | scpNotReachable
  /-- The message is a service response that creates or modifies a resource. -/
  | changesResourceInResponse
  /-- The message is a service request, and its sender can also act as a producer for later requests of the receiver. -/
  | consumerCanAlsoProduce
  /-- The message is a service request that creates or modifies an explicit or implicit subscription, or the response to a notification. -/
  | givesSubscription
  /-- The message is a service response that creates or updates an explicit or implicit subscription, or a notification request. -/
  | answersSubscription
  /-- The message is a service request that creates a callback resource other than for notifications, or the response to a callback request. -/
  | givesCallbackResource
  /-- The message is a callback request by which the producer updates the binding of the resource context. -/
  | callbackUpdatesBinding
  /-- The node received a Binding Indication. -/
  | bindingReceived
  /-- The node has a stored Binding Indication for the target of the request. -/
  | bindingStored
  /-- A new Binding Indication came for the same resource or scope. -/
  | newBindingReceived
  /-- The producer or the consumer that owns the resource has been replaced by another one. -/
  | resourceOwnerChanged
  /-- In an inter-AMF mobility, the target AMF notifies that the ID of the AMF event subscription has changed. -/
  | subscriptionIdChanged
  /-- The resource URI of a Location header, or the notification or callback URI, is available. -/
  | storedUriAvailable
  /-- This URI is not reachable. -/
  | storedUriUnreachable
  /-- The binding level is NF service set, NF instance or NF set, and alternative NF service instances are available within the preferred binding entity. -/
  | alternativeInBoundEntity
  /-- The binding entity of the binding level can be selected. -/
  | boundEntityAvailable
  /-- Only one NF service instance can serve the resource, as the instances of the service do not share it. -/
  | onlyOneInstanceCanServe
  /-- The receiver indicated that it supports the no-redundancy indication for the API. -/
  | receiverSupportsNoRedundancy
  /-- The instance that owns the resource is part of an NF set, an AMF set or an NF service set. -/
  | ownerIsInASet
  /-- The NF profile of the owner says that it supports NF service persistence within the NF instance. -/
  | ownerHasServicePersistence
  /-- The producer has different sets of NF service instances, for example for different slices. -/
  | servesByDifferentSets
  /-- The Binding Indication is for several contexts. -/
  | bindingForSeveralContexts
  /-- Binding Indications for several contexts are supported, as the features of the API indicate. -/
  | groupBindingSupported
  /-- The message creates the resource or session context. -/
  | createsContext
  /-- The message updates the Binding Indication of a group of contexts. -/
  | updatesGroupBinding
  /-- Several resource or session contexts have the same resilience information. -/
  | severalContextsShareIt
  /-- The Binding Indication is for services that the consumer can provide later as a producer. -/
  | bindingForOtherServices
  /-- The Binding Indication is for notifications of the change of a subscription. -/
  | bindingForSubscriptionChanges
  /-- The Binding Indication is for notification or callback requests. -/
  | bindingForNotifications
  /-- The other service is one of an SMF, and the request is related to the PDU session for which the Binding Indication came. -/
  | smfServiceOfSameSession
  /-- The other service is one of an AMF, and the request is related to the UE for which the Binding Indication came. -/
  | amfServiceOfSameUe
  /-- The NF profile of the consumer has a Binding Indication for the default notification subscription. -/
  | bindingInProfile
  /-- The notification is for a specific NF instance or NF service instance. -/
  | targetsSpecificInstance
  /-- The Binding Indication has a service name, or binds to an NF service instance or an NF service set. -/
  | bindingNamesAService
  /-- The binding information has changed. -/
  | bindingHasChanged
  /-- The service request creates a resource and a subscription. -/
  | createsResourceAndSubscription
  /-- The node has a cache. -/
  | keepsCache
  /-- The NF is prepared to consume a type of notifications. -/
  | consumesNotifications
  /-- The request received has 3gpp-Sbi-Max-Forward-Hops with the node type "scp". -/
  | hopLimitReceived
  /-- The request received has 3gpp-Sbi-Scp-apiRoot. -/
  | scpApiRootReceived
  /-- The NF registers no port number in the NRF. -/
  | registersNoPort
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
  `"path and query of the target URI"`; `"host of the target"`: the FQDN or the IP address of the target NF service, or the host in the callback URI or link relation URI that is the target. `"apiRoot of the next hop"`: of the SCP or SEPP to which the request goes. `"callback URI"`: that to which a notification is to be sent.
  `"API version of the consumer"`, `"API version of the intermediate NF"`: a major version that it supports of the API of the target NF, such as `"2"`. `"received Consumer-Info"`: an element of the 3gpp-Sbi-Consumer-Info headers that the intermediate NF received.
  `"supported features of the consumer"`, `"supported features of the producer"`: a value of the type SupportedFeatures, for the API. `"private enterprise code"`: that of the vendor whose data the body has.
  `"API URI of the service"`: the URI of the service to which the access failed. `"required scope"`: the scopes necessary to access the resource, as the scope attribute has them.
  `"content encoding supported in requests"`: one for each encoding. `"SUPI"`, `"UE identifier"`: those of the UE to which the message is related, as 3gpp-Sbi-Correlation-Info writes them; the second one is one that the sender knows. `"stored UE identifier"`: that stored with the subscription.
  `"own service instance"`: the NF service instance ID of the sender; `"FQDN of the destination"`: that of the destination NF. `"status of the upstream response"`: the status code that the producer received from another producer, such as `"503"`. `"milliseconds of the original request"`: the value of 3gpp-Sbi-Max-Rsp-Time in the request because of which this one is sent to an upstream service.
  `""path and query after the apiRoot"`: those of the target URI without its deployment-specific string; for a callback URI of which it is not known whether it has one, the whole path. `"cache key of this apiRoot"`: the value of `ck` that the client gave before for the same apiRoot. `"authority by local configuration"`: what the client is configured to put in :authority when the target is not selected.
  `""callback URI prefix"`: the deployment-specific string of the callback URI. `"NF type of the consumer"`, `"NF type of the producer"`. `"major version of the request URI"`, such as `"2"`. `"network on whose behalf"`: the PLMN ID or SNPN ID on whose behalf the request is sent, written as a value of the header.
  `"allowed purpose between PLMNs"`: at a SEPP, a value of N32Purpose that it allows between the source and the target network of the request: one that it is configured with, for a request from its own network, one negotiated with its peer, for a request from the peer SEPP. `"between visited networks"`, `"true"`: the request goes between AMFs, or between SMFs, of two different visited PLMNs.
  `""absolute URI of the created resource"`: the Location received, resolved with the target URI of the request sent to the producer. `"URI of the new target"`: to which the request is redirected. `"access token obtained from the NRF"`: by the SCP, for this request.
  `""stored Binding Indication"`: the one that the sender keeps for the resource, subscription, callback or service of the request, as 3gpp-Sbi-Binding has it. `"Binding Indication of the source NF"`: the one that an intermediate NF received for the event notifications.
  `""clause of the callback"`: the specification and the clause that define the callback procedure, such as `"29.502 5.2.2.10"`. `"name built for the callback"`: the API name of the heading of the annex A.x of that specification, an underscore, and the name of the callback service operation in the OpenAPI file.
  `"methods of the target resource"`: one for each HTTP method that the resource of the request supports, as the sender of the response knows them. `"service names of the producer"`: one for each NF service name that the NF type of the producer of the request offers.
* `networkFromConfiguration`: the sender could not determine the source network uniquely, and took a configured value.
* `retryOf exchange`: this request repeats that one. `toAlternative`: it goes to another server than that one did. `firstServerOverloaded other`: the server of that one is overloaded; `other`: there is an alternative server.
* `updatesSeveral`: the Binding Indication replaces one that was given for several contexts. `exclusive`: the target resource was given with a Binding Indication that has `no-redundancy`. `receiverKnowsNoRedundancy b`: the receiver is known to support this parameter, or not. `updatedBinding`: the message is the occasion to tell a changed Binding Indication.
* `excludes level id`: the sender knows an NF, or a part of it, that the SCP shall not select: `"nfservinst"`, `"nfserviceset"`, `"nfinst"` or `"nfset"`, and its identifier.
* `tlsWithTargetHeader`: between SEPPs, TLS is used with the 3gpp-Sbi-Target-apiRoot header.
* `fromCache`: a proxy returns this response from its cache. `createdElsewhere`: the resource is created in another NF service producer than the one addressed. `redirectsTo kind`: the response sends the client to another SCP or SEPP. `selected`: the SCP selected or reselected the server for this request. `selectionInTargetNetwork`: NF selection at the target PLMN is possible.
* `holds condition b`: this circumstance holds, or it does not. What is not written is not known. `pseudoHeaders fields`: the pseudo-header fields of the HEADERS frame of the request, with their names such as `":path"`, and the field `"host"` if the request has a Host header beside them. `advertises uri`: the request gives this NF Service Advertisement URI.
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
  | holds (condition : SbiCondition) (b : Bool)
  | pseudoHeaders (fields : List (String × String))
  | advertises (uri : String)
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

/-- What a node does, or decides, that its messages alone do not show. "A specification" is the subject of those that are about the definition of an API.
From: 29.500 4.1, 29.500 6.1, 29.500 6.2, 29.500 6.3, 29.500 6.4, 29.500 6.5, 29.500 6.6, 29.500 6.7, 29.500 6.8, 29.500 6.9, 29.500 6.11, 29.500 6.13, 29.500 6.10, 29.500 6.12 -/
inductive SbiChoice where
  /-- It interacts with the other functions as the service based architecture says, by offering and consuming services. -/
  | interactsThroughServices
  /-- It keeps this service independent of its other services in this respect. -/
  | keepsServiceIndependent
  /-- It stores the NF Service Advertisement URI and discovers with it the services of the consumer. -/
  | usesAdvertisedUri
  /-- It uses TLS on the connection. -/
  | usesTls
  /-- It connects to an authority server of the target resource, or to a proxy. -/
  | connectsToServerOrProxy
  /-- A proxy connects inbound with the :authority pseudo-header. -/
  | connectsByAuthority
  /-- A proxy also uses other headers or the content to connect inbound. -/
  | connectsByOtherHeadersOrContent
  /-- It uses telescopic FQDNs and 3gpp-Sbi-Target-apiRoot at the same time. -/
  | usesBothTlsMethods
  /-- It replaces the FQDN of the other PLMN by a telescopic FQDN. -/
  | formsTelescopicFqdn
  /-- It routes the request as 29.500 6.10.2 says for indirect communication, the SEPP having the role of the SCP. -/
  | appliesIndirectRouting
  /-- It ignores 3gpp-Sbi-Target-apiRoot and routes the request with the telescopic FQDN. -/
  | routesByTelescopicFqdnOnly
  /-- It forwards the messages as they are, without reformatting, on a TLS connection to the other SEPP that is already established. -/
  | forwardsAsIsOnEstablishedTls
  /-- It forwards the messages to the other SEPP with HTTPS. -/
  | usesHttpsToPeerSepp
  /-- A network function offers several NF services, as it has several functionalities. -/
  | offersSeveralServices
  /-- A service has more than one NF service operation. -/
  | hasSeveralOperations
  /-- It communicates with the other one through an SCP. -/
  | communicatesIndirectly
  /-- It is the HTTP client, on a TCP connection for this direction only. -/
  | hasOwnConnectionAsClient
  /-- It is the HTTP server, on the connection of the other direction. -/
  | actsAsHttpServer
  /-- It gives a callback URI, with the endpoint and the correlation ID of the notifications. -/
  | givesCallbackUri
  /-- A specification describes the notification as 29.501 5.3.7 says. -/
  | specifiesItAsStandalone
  /-- It resolves the FQDN with DNS to set the TCP connection up. -/
  | resolvesWithDns
  /-- It gives a default callback URI, for use between PLMNs or inside one. -/
  | givesDefaultCallbackUri
  /-- It writes the body of the notification with the features and the encodings that 3gpp-Sbi-Consumer-Info gives for the consumer. -/
  | bodyFollowsConsumerInfo
  /-- It finds out in which PLMN the other side is, the target NF or the consumer, and adapts the root of the callback URI to it. -/
  | adaptsCallbackRootToThePlmn
  /-- It replaces the root of the callback URI by the one for use inside the PLMN. -/
  | changesCallbackRoot
  /-- The source AMF gives the information of 3gpp-Sbi-Consumer-Info to the target AMF. -/
  | forwardsConsumerInfoToTargetAmf
  /-- It considers the subscription as no longer valid and terminates it. -/
  | terminatesSubscription
  /-- It keeps on sending notification requests to this consumer. -/
  | keepsSendingNotifications
  /-- It uses the load or the capacity to select an NF instance. -/
  | selectsByLoadOrCapacity
  /-- It includes 3gpp-Sbi-Lci, or 3gpp-Sbi-Oci, the one that it is about, in a message to its peer. -/
  | includesControlHeader
  /-- It leaves the header out because the peer does not support the feature. -/
  | leavesInfoOutForLackOfSupport
  /-- It sends an additional message only to convey the information, instead of using one that it sends anyway. -/
  | sendsMessageOnlyForInfo
  /-- It ignores the header received. -/
  | ignoresControlHeader
  /-- It balances the load among the candidates by the load information that has the most recent timestamp for each scope. -/
  | balancesByMostRecentLoad
  /-- A SEPP tells its own load or overload. -/
  | advertisesOwnControlInfo
  /-- A SEPP puts its own header in the outer N32-f message, not within its content. -/
  | putsInfoInOuterN32Message
  /-- It conveys the information with a delay that lets it serve its purpose. -/
  | conveysChangeInTime
  /-- It conveys its overload control information to this receiver. -/
  | conveysOverloadInfo
  /-- It handles each piece of information independently of the others, and keeps the one of a wider scope when it stores one of a narrower scope. -/
  | handlesEachInfoAlone
  /-- For a target, it applies the information with the finer scope. -/
  | appliesFinerScope
  /-- It includes all the information applicable to the SMF instance, service instance or set, even if only a part of it changed. -/
  | includesFullSet
  /-- It gives overload information for the whole SMF instance, service instance or set. -/
  | sendsInfoForWholeLevel
  /-- It uses the Timestamp to put the information received in its order, and to see whether it changed. -/
  | ordersByTimestamp
  /-- It replaces the stored information by that received; not doing it, it discards that received and goes on with the stored one. -/
  | overwritesStoredInfo
  /-- It gives a new Timestamp to its overload control information. -/
  | updatesOverloadTimestamp
  /-- It takes the sender as overloaded. -/
  | considersPeerOverloaded
  /-- It takes the overload of the peer as ended because of this message. -/
  | considersOverloadEnded
  /-- It restarts the timer of the period of validity for this scope. -/
  | restartsValidityTimer
  /-- The Load-Metric that it gives is the present use, as a percentage of all the resources configured for the S-NSSAIs and DNNs indicated. -/
  | measuresLoadAgainstSliceResources
  /-- It applies the overload information of the S-NSSAI and DNN. -/
  | appliesSliceOverloadInfo
  /-- It subscribes at the NRF to notifications of the changes in the load of this producer. -/
  | subscribesToLoadAtNrf
  /-- It reduces also the requests to the services that the same NF produces. -/
  | reducesRequestsToItsServices
  /-- It goes on giving preferential treatment to these requests. -/
  | prefersPriorityUsers
  /-- It performs overload control. -/
  | performsOverloadControl
  /-- It reduces the requests that it sends to the overloaded peer. -/
  | abatesTraffic
  /-- It diverts the traffic rather than throttle it. -/
  | divertsRatherThanThrottles
  /-- It chooses the requests to abate by the priority determined for each message. -/
  | abatesByMessagePriority
  /-- It throttles this request. -/
  | throttlesPriorityRequest
  /-- It monitors the rejected and timed-out traffic in comparison with the accepted one. -/
  | monitorsRejectedTraffic
  /-- It adapts the traffic so that the rate between accepted and rejected requests improves with time, until all are accepted once the overload is over. -/
  | improvesAcceptedRate
  /-- It takes care of detecting infinite redirection loops. -/
  | detectsRedirectionLoops
  /-- It redirects its requests to this other entity. -/
  | redirectsToThisEntity
  /-- It fails the request and treats it as if the destination had rejected it. -/
  | treatsAsRejectedByDestination
  /-- It applies message throttling to the message. -/
  | throttlesMessage
  /-- It uses the Loss algorithm. -/
  | usesLossAlgorithm
  /-- It asks for the reduction by giving the percentage as Overload-Reduction-Metric in 3gpp-Sbi-Oci. -/
  | asksByReductionPercentage
  /-- It extends the registration timers of the UEs that try to get access to the IMS network. -/
  | extendsRegistrationTimers
  /-- It indicates to the NRF that it supports the feature. -/
  | indicatesSupportToNrf
  /-- The NRF indicates to the consumer that the producer supports the feature. -/
  | indicatesSupportToConsumer
  /-- The NRF gives in its response the capacity or the load of the NF instance or NF service instance. -/
  | givesLoadOrCapacity
  /-- It uses the congestion control of TCP between the two TCP endpoints, or the flow control and the limit of concurrent streams of HTTP/2 for a connection. -/
  | usesTransportCongestionControl
  /-- It keeps no state of its own. -/
  | becomesStateless
  /-- It stores its own structured data in the UDR. -/
  | storesOwnDataInUdr
  /-- Several stateless instances of it are in one set of NF instances. -/
  | deploysInstancesInASet
  /-- It groups the instances of a service in an NF Service Set. -/
  | groupsInstancesInServiceSet
  /-- A group consists of several sets. -/
  | groupsSeveralSets
  /-- It gives its GUAMI, or information about a backup AMF, in addition to the callback URI. -/
  | givesGuamiOrBackupAmf
  /-- It gives the name of the AMF service to which the notifications go. -/
  | namesServiceForNotifications
  /-- The service that it names is one that it produces and has registered in the NRF, or a custom service registered in the NRF for these notifications. -/
  | namesServiceOfTheNrf
  /-- It gives the API URIs of the NRF in 3gpp-Sbi-Nrf-Uri-Callback. -/
  | givesCallbackNrfUri
  /-- It uses the Nnrf_NFDiscovery service to find the others of the set, or the backup AMF. -/
  | discoversOthersOfTheSet
  /-- It reselects with the NRF discovery URI of 3gpp-Sbi-Nrf-Uri-Callback. -/
  | discoversWithCallbackNrfUri
  /-- It looks for the same AMF service at the AMFs of the set or at the backup AMF, and sends to the endpoint address and with the callback URI prefix of this service. -/
  | usesEndpointOfSameService
  /-- It sends to an endpoint address registered in the NF profile of the AMF. -/
  | usesEndpointOfNfProfile
  /-- It subscribes to GUAMI changes with AMFStatusChange of the Namf_Communication service. -/
  | subscribesToAmfStatus
  /-- It becomes aware that the peer has changed. -/
  | noticesPeerChange
  /-- It answers with a 3xx redirection to the instance that replaces it. -/
  | redirectsToNewPeer
  /-- It selects a new peer. -/
  | selectsNewPeer
  /-- It bases the reselection on the binding information. -/
  | reselectsByBinding
  /-- It reselects as 23.527 6.5.3 says for a producer, and 6.6.3 for a consumer. -/
  | reselectsWithoutBinding
  /-- It uses the default notification URI of the default notification subscription of the reselected consumer. -/
  | usesDefaultNotificationUri
  /-- It replaces the authority and the callback URI prefix, if any, of the notification URI by those of the new consumer. -/
  | rewritesCallbackUri
  /-- It reuses the port number and the callback URI prefix of the old notification URI. -/
  | reusesOldPortAndPrefix
  /-- It replaces the apiRoot of the resource URIs by that of the new producer. -/
  | replacesApiRoot
  /-- It uses the new URI in all subsequent communication. -/
  | keepsUsingNewUri
  /-- It handles the message, or answers with a 3xx redirection to a new instance or with another HTTP error. -/
  | handlesRedirectsOrRejects
  /-- It accepts the message from any instance of the set. -/
  | acceptsFromAnyOfTheSet
  /-- It updates the peers with its new callback URI. -/
  | givesNewCallbackUri
  /-- It updates the existing subscription, or creates a new one, depending on the API. -/
  | updatesOrReplacesSubscription
  /-- It gives the new URI in a service update request. -/
  | updatesByServiceRequest
  /-- It gives a binding indication. -/
  | givesBindingIndication
  /-- It includes an updated binding indication in the message. -/
  | givesUpdatedBinding
  /-- It gives information about a backup AMF in a suitable resource. -/
  | givesBackupAmf
  /-- It generates a new resource URI and returns it to the consumer, for example in a 3xx redirection. -/
  | returnsNewResourceUri
  /-- An SCP reselects the target with the Routing Binding Indication or the 3gpp-Sbi-Discovery headers of the request. -/
  | reselectsByProvidedInfo
  /-- A specification gives the API a new major version in its URI. -/
  | upgradesApiVersion
  /-- The features are negotiated with the supported feature mechanism, separately for this API. -/
  | negotiatesPerApi
  /-- A specification gives the resource an attribute of the SupportedFeatures type. -/
  | hasFeaturesAttribute
  /-- A specification puts an attribute of the SupportedFeatures type in the request and the response of a suitable custom operation or notification. -/
  | hasFeaturesInRequestAndResponse
  /-- A specification puts this attribute in the outermost data structure. -/
  | putsFeaturesInOutermostStructure
  /-- It leaves out of the response the attributes and enumerated values that are relevant only to the feature. -/
  | omitsWhatNeedsTheFeature
  /-- It sends the attribute or value, or applies the procedure. -/
  | usesElementOfFeature
  /-- A specification makes the attribute mandatory in a data structure. -/
  | mandatesElementOfFeature
  /-- It applies the features negotiated for the resource, or for the API. -/
  | appliesNegotiatedFeatures
  /-- It takes as supported the features that it supports among those that the consumer registered in the NRF. -/
  | takesCommonFeaturesWithNrf
  /-- It gives in the notification the features that both the consumer and itself support. -/
  | givesFeaturesInNotification
  /-- It ignores the unknown attribute or value. -/
  | ignoresUnknownElement
  /-- It uses a feature that is not among those negotiated. -/
  | usesFeatureNotNegotiated
  /-- It registers in the NRF all the features that it supports in this role. -/
  | registersAllFeatures
  /-- The definition lets vendors add their own data. -/
  | isExtensibleByVendors
  /-- A specification defines a new query parameter. -/
  | definesNewQueryParameter
  /-- A specification defines a feature for the new query parameters. -/
  | definesFeatureForParameters
  /-- A specification defines one feature for all these parameters. -/
  | definesSingleFeature
  /-- It determines by feature negotiation whether the producer supports the parameter before it uses it. -/
  | checksSupportFirst
  /-- It is ready for a successful response that does not match all the query parameters, and acts accordingly. -/
  | isReadyForUnfilteredResult
  /-- It takes from the features returned which query parameters the producer does not support. -/
  | derivesUnsupportedParameters
  /-- A specification makes sure that the new parameter causes no backward compatibility problem with producers of an earlier version. -/
  | checksBackwardCompatibility
  /-- It uses the query parameter. -/
  | usesParameterAnyway
  /-- It uses an OAuth 2.0 access token for the operation. -/
  | usesOAuth
  /-- As the authorization server, it gives Bearer access tokens to the consumers. -/
  | issuesBearerTokens
  /-- Before it gives access to the resource, it validates the token, its expiry and its scope. -/
  | validatesTokenBeforeAccess
  /-- It requires only the service name as scope. -/
  | requiresServiceNameOnly
  /-- It requires the service name and the scope of the operation, the resource and the service, both. -/
  | requiresServiceNameAndOperationScope
  /-- It finds the additional scopes in the authorization information that the producer registered in the NRF. -/
  | findsScopesInProducerProfile
  /-- It accepts or rejects the request by its local configuration. -/
  | decidesByLocalConfiguration
  /-- It follows the application layer security procedures of 33.501 13.2. -/
  | followsApplicationLayerSecurity
  /-- It protects the messages with JOSE as 33.501 13.2.4 says. -/
  | protectsWithJose
  /-- The consumer is authenticated with a client credentials assertion, as 33.501 13.3.8 says. -/
  | authenticatesWithAssertion
  /-- It verifies the client credentials assertion as 33.501 13.3.8.3 says. -/
  | verifiesAssertion
  /-- It proceeds as Figure X.2-1 of 33.501 says. -/
  | followsDccfProcedure
  /-- Its request to the producer targets the existing subscription. -/
  | targetsExistingSubscription
  /-- Its request modifies the subscription to satisfy the requirements of the new source NF. -/
  | modifiesSubscriptionForSource
  /-- Its request extends the expiry time of the subscription, sets an attribute to its current value with PATCH, or gives the same subscription information with PUT. -/
  | extendsExpiryOrRepeats
  /-- It considers the source NF as authorized to access the data. -/
  | considersSourceAuthorized
  /-- It repeats the same request with a new OAuth 2.0 access token. -/
  | repeatsWithNewToken
  /-- It uses stream priority as the mechanism for the priority of messages. -/
  | usesStreamPriorityMechanism
  /-- It uses the value of 3gpp-Sbi-Message-Priority. -/
  | usesHeaderForPriority
  /-- It processes the frame and its headers, without rejecting them, as if they had no stream priority information. -/
  | processesAsWithoutStreamPriority
  /-- They are defined in a consistent and coordinated way, with the default priority in mind. -/
  | definesThemConsistently
  /-- Messages of higher priority are a small part of all messages in normal conditions. -/
  | keepsHighPrioritiesRare
  /-- The same priority values are defined in the same order on all service based interfaces. -/
  | usesSameValuesOnAllSbis
  /-- Services of lower priority are blocked for it. -/
  | blocksLowerPriorities
  /-- It selects a priority value appropriate for the priority service, in requests and responses. -/
  | selectsValueOfPriorityService
  /-- It ranks these messages by their own priority. -/
  | ranksByOwnPriority
  /-- It prioritises the requests by the priority level that they require. -/
  | prioritisesRequests
  /-- It maps the value of the header to a Weight and includes it in the HEADERS of the request. -/
  | mapsValueToWeight
  /-- It determines by the priority level of the response the order in which it is handled and the resources used for it. -/
  | handlesResponseByPriority
  /-- It determines with 3gpp-Sbi-Message-Priority the order in which the request is handled and the resources used for it. -/
  | handlesRequestByPriority
  /-- It decides by 3gpp-Sbi-Message-Priority what it throttles. -/
  | throttlesByMessagePriority
  /-- It decides by stream priority information what it throttles. -/
  | throttlesByStreamPriority
  /-- It sets the stream priority in a HEADERS or a PRIORITY frame. -/
  | setsStreamPriority
  /-- It selects the route of the message by its priority. -/
  | selectsRouteByPriority
  /-- It orders the messages that it relays by their priority. -/
  | ordersRelayedMessages
  /-- It places messages into traffic classes and marks them with a DSCP. -/
  | marksMessages
  /-- It has one connection to the peer for each DSCP value. -/
  | hasConnectionPerDscp
  /-- All messages that it sends on one connection have the same traffic class and DSCP. -/
  | keepsOneDscpOnConnection
  /-- It considers 3gpp-Sbi-Message-Priority to choose the connection for the message. -/
  | choosesConnectionByPriority
  /-- It sends an OPTIONS request for the target resource to find it out. -/
  | sendsOptions
  /-- It takes the content encodings that the peer supports from Accept-Encoding. -/
  | learnsFromAcceptEncoding
  /-- It takes the content encodings that the consumer supports in notification requests from 3gpp-Sbi-Notif-Accepted-Encoding. -/
  | learnsFromNotifEncoding
  /-- Its clock is synchronized with NTP. -/
  | isNtpSynchronized
  /-- It uses the detection of late requests with this peer. -/
  | appliesLateDetection
  /-- It checks that the request has not already timed out at the client that originated it. -/
  | checksTimeout
  /-- It checks this again during the processing. -/
  | checksTimeoutAgain
  /-- It rejects the request, or drops it. -/
  | rejectsOrDrops
  /-- It initiates the release of these resources. -/
  | releasesUpstreamResources
  /-- It stores the UE identifier with the subscription. -/
  | storesUeIdentifier
  /-- It chooses one that complies with the requirements of the interface and with the security requirements. -/
  | followsSecurityForIdentifier
  /-- The operator does not allow some UE identifiers in the header for certain messages. -/
  | forbidsIdentifier
  /-- It includes in this request 3gpp-Sbi-Correlation-Info unmodified as it was received. -/
  | copiesCorrelationInfo
  /-- It considers the deployment-specific prefix of the SCP to be empty. -/
  | takesScpPrefixAsEmpty
  /-- It uses delegated discovery through the SCP that it does not know. -/
  | delegatesDiscoveryToUnknownScp
  /-- It gives this communication the same level of security as direct communication has. -/
  | keepsSecurityOfDirectCommunication
  /-- It interacts with its SCP, or the SCP with it, by HTTP without TLS. -/
  | usesPlainHttpWithScp
  /-- It sends the request through another SCP on its way to the server. -/
  | sendsThroughAnotherScp
  /-- It applies the routing mechanisms of 6.1, with what 6.10.2 adds or modifies. -/
  | followsGeneralRouting
  /-- It uses the routing mechanism of 6.10.2, for an SCP that is known: the request is addressed to the SCP. -/
  | routesByKnownScp
  /-- It uses the routing mechanism of 6.10.2A: it addresses the target, and the SCP intercepts the request. -/
  | routesThroughInterceptingScp
  /-- It connects directly to an authority for the target resource, through an available SCP that acts as an interception proxy. -/
  | connectsToTargetThroughInterceptingScp
  /-- It sets up for this hop HTTP(S) connections that are separate from those of the other hops. -/
  | setsUpSeparateConnections
  /-- It manages these HTTP/2 connections as 5.2.6 says. -/
  | followsConnectionManagement
  /-- It distinguishes the objects of its cache by the cache key query parameter. -/
  | distinguishesCacheObjectsByKey
  /-- It selects, or reselects, the NF instance or NF service instance to which it sends the request. -/
  | selectsServerInstance
  /-- It delegates the discovery and selection of the instance to the next SCPs. -/
  | leavesSelectionToNextScp
  /-- It selects a target NF service instance for the request. -/
  | selectsTarget
  /-- It uses the NRF that 3gpp-Sbi-Nrf-Uri indicates. -/
  | usesIndicatedNrf
  /-- It discovers and selects the target by its own configuration, without the NRF. -/
  | selectsWithoutNrf
  /-- It includes in the discovery request to the NRF the query parameters of the discovery headers that it does not support. -/
  | passesFactorToNrf
  /-- It rejects the request because of these headers. -/
  | rejectsUnsupportedFactor
  /-- It selects an instance that supports the major version of the request URI. -/
  | selectsRequestedMajorVersion
  /-- It registers in its NF profile, or in its NF services, default notification subscriptions, with the notification endpoint for each type of notification. -/
  | registersDefaultSubscriptions
  /-- It is configured with the types of the default notifications that it has to generate, and lets the SCP discover and select the consumer. -/
  | usesConfiguredNotificationTypes
  /-- It asks the NRF for the default notification subscriptions of a consumer, and sends the notifications to their endpoints. -/
  | discoversDefaultSubscriptions
  /-- It uses the notification type, and with it the N1 message class or N2 information class, to select the endpoint, or to locate the default notification subscription. -/
  | selectsEndpointByNotificationType
  /-- It reselects another consumer for the default notification. -/
  | reselectsNotificationTarget
  /-- It uses the binding information associated with the default notification subscription to reselect. -/
  | usesBindingOfDefaultSubscription
  /-- It reselects with the Routing Binding Indication, or else with the discovery headers and 3gpp-Sbi-Request-Info. -/
  | reselectsByBindingOrFactors
  /-- It fetches the notification endpoint from the default notification subscription that the new consumer registered. -/
  | fetchesEndpointOfNewConsumer
  /-- It discovers the producer with the NRF, and selects an NF (service) set or an NF (service) instance. -/
  | discoversAndSelectsItself
  /-- It applies the feature negotiation of 6.6.2, with what 6.10.6 adds. -/
  | followsFeatureNegotiation
  /-- It derives from 3gpp-Sbi-Callback that the request is a notification or callback request. -/
  | treatsRequestAsCallback
  /-- It can tell where the request failed: at the SCP or SEPP that it was sent to, or at the server itself. -/
  | tellsWhichHopFailed
  /-- It sends the request again, or its next requests, through another SCP or SEPP if an SCP or SEPP rejected the request, or to another HTTP server if the server did. -/
  | sendsByAnotherPath
  /-- It considers that the request cannot be served anywhere. -/
  | considersRequestUnservable
  /-- It retries the request, at the same HTTP server instance or at another one. -/
  | retriesAtAnyServer
  /-- It can tell whether the SCP tried to send the request to another HTTP server instance. -/
  | tellsWhetherScpRetried
  /-- It uses request-retransmitted to determine whether it may send the request to another HTTP server instance. -/
  | decidesRetryByResponseInfo
  /-- It takes the entity that the Server header names, the next hop SCP or SEPP or the HTTP server, for the originator of the error. -/
  | takesServerHeaderForOrigin
  /-- It takes for granted that its next hop SCP or SEPP is not the originator of the error. -/
  | rulesOutTheRelayAsOrigin
  /-- It forwards the HTTP status code and the application error unmodified. -/
  | forwardsErrorUnmodified
  /-- It sends the request to the new target NF service instance, through the same or another SCP. -/
  | followsRedirectionToNewTarget
  /-- It forwards the 3xx response towards the client. -/
  | forwardsRedirection
  /-- It sends the request to the new target NF service instance, and does not forward the redirection. -/
  | sendsToNewTargetItself
  /-- It sends the request to the target NF service instance through the SCP or SEPP that the response indicates. -/
  | sendsThroughIndicatedRelay
  /-- It ignores the Location header. -/
  | ignoresLocationHeader
  /-- It uses the apiRoot in targetScp or targetSepp as the apiRoot of the request URI. -/
  | usesApiRootOfIndicatedRelay
  /-- It checks whether "SCP-" and its own FQDN is in the Via headers received. -/
  | looksForItselfInVia
  /-- It checks whether the value of 3gpp-Sbi-Max-Forward-Hops is zero. -/
  | checksHopsLeft
  /-- It applies 33.501 13.4.1.3 to the authorization of service access: 13.4.1.3.2 with delegated discovery, 13.4.1.3.1 without. -/
  | followsIndirectAuthorization
  /-- It includes in the Authorization header the access token that it received in a previous service response. -/
  | includesTokenOfEarlierResponse
  /-- It takes the access token received in a previous service response as valid for the new service request. -/
  | takesTokenAsValid
  /-- It determines the scope required for the request with 3gpp-Sbi-Access-Scope. -/
  | determinesScopeByHeader
  /-- It also uses, to determine this scope, the scopes that the producer requires by its NF profile. -/
  | determinesScopeByProducerProfile
  /-- It requests from the NRF an access token for the scopes that are both in 3gpp-Sbi-Access-Scope and expected by the producer. -/
  | requestsIntersectionOfScopes
  /-- It adds the scopes of 3gpp-Sbi-Other-Access-Scopes to those that it requests from the NRF. -/
  | requestsOtherScopes
  /-- It uses for the request the access token that is available: that of the request, or one of its cache. -/
  | reusesAvailableToken
  /-- It considers that the access token has a valid scope for the request. -/
  | takesPartialTokenAsValid
  /-- It requests an access token from the NRF for this service request. -/
  | requestsTokenForRequest
  /-- It grants an access token restricted to the scopes that are allowed. -/
  | grantsTokenForAllowedScopes
  /-- It indicates the allowed scope in the scope parameter of the Access Token Response. -/
  | indicatesAllowedScope
  /-- It fails the service request because a scope of 3gpp-Sbi-Other-Access-Scopes was not granted. -/
  | failsForOtherScope
  /-- It stores the access token of the response, and uses it in the next service requests for which it is valid. -/
  | storesTokenOfResponse
  /-- It forwards the 401 or 403 response to the consumer. -/
  | forwardsTheRefusal
  /-- It deletes the access token that was refused. -/
  | deletesRefusedToken
  /-- It repeats the request without access token, or with another one. -/
  | repeatsWithoutTheToken
  /-- It repeats the request with the access token that was refused. -/
  | repeatsWithTheSameToken
  /-- It requests a new access token from the NRF and repeats the request with it. -/
  | repeatsWithTokenOfNrf
  /-- It considers the error information of the response, for example the scopes or claims required. -/
  | considersErrorInformation
  /-- It includes in the service request an access token that is valid for the target NF type and the NF set of the producer, and not for one NF instance only. -/
  | includesTokenForAnyInstance
  /-- It reselects the target NF service instance within the same NF (service) set. -/
  | reselectsWithinTheSet
  /-- It applies the requirements of 6.10.5 on selection without delegated discovery. -/
  | followsSelectionWithoutDelegation
  /-- It applies the requirements of 6.10.11.2 on authorization with delegated discovery. -/
  | followsAuthorizationWithDelegation
  /-- It routes the request as 6.10.2 or 6.10.2A say for indirect communication. -/
  | routesAsWithAnScp
  /-- It routes the request as 6.10.2 says from an SCP to a next hop SCP. -/
  | routesAsBetweenScps
  /-- It determines the SEPP to which it sends the request with the target PLMN ID or SNPN ID of the discovery headers. -/
  | choosesSeppByTargetNetwork
  /-- It selects another SCP in the target domain. -/
  | selectsAlternativeScp
  /-- It routes the request to the target NF instance as 6.1 says, or as 6.10.2 says through another SCP. -/
  | routesToTargetAsUsual
  /-- It stores the Binding Indication, in the place of the one that it had for the same resource or scope. -/
  | storesBinding
  /-- It considers that the Binding Indication received earlier has not changed. -/
  | keepsStoredBinding
  /-- It deletes the Binding Indication received earlier from the old owner of the resource, and replaces it by the new one, if there is one. -/
  | deletesOldBinding
  /-- It sets the target with the URI received in the Location header, or with the notification or callback URI. -/
  | addressesStoredUri
  /-- It sends the request to another NF service instance of the preferred binding entity. -/
  | addressesInstanceOfBoundEntity
  /-- It selects the binding entity of the binding level. -/
  | selectsBoundEntity
  /-- It considers that the resource is bound exclusively to one NF service instance. -/
  | considersExclusivelyBound
  /-- It gives one Binding Indication for several resource or session contexts. -/
  | givesOneBindingForSeveral
  /-- It updates the Binding Indication of the group towards each resource URI with another apiRoot, or each notification URI with another authority or callback-uri-prefix. -/
  | updatesBindingAtEachRoot
  /-- It uses the binding information to select or reselect an NF that has access to the context. -/
  | selectsByBinding
  /-- It uses this binding information for its later requests to that service of the original consumer, for contexts that exist or for new ones. -/
  | usesBindingForOtherService
  /-- It gives in its NF profile a Binding Indication for the default notification subscription. -/
  | registersBindingInProfile
  /-- It fetches the Binding Indication from the NF profile of the consumer. -/
  | fetchesBindingFromProfile
  /-- It updates the Binding Indication in its NF profile. -/
  | updatesBindingInProfile
  /-- It sends the notifications to the entity to which they are bound: the NF instance or NF set of the binding level; if a service name was received, this service of it; or the NF service instance or NF service set of the binding level. -/
  | sendsToBoundConsumer
  /-- It looks for another notification endpoint in the NF service registered in the NRF; otherwise, in the NF profile. -/
  | looksUpEndpointAtServiceLevel
  /-- It derives the notification or callback URI as 6.5.2.2 and 6.5.3.2 say, and uses it in the next notifications. -/
  | derivesAlternativeUri
  /-- It binds the created resource and the created subscription to the same (service) set of producers, or to the same producer instance. -/
  | bindsResourceAndSubscriptionAlike
  /-- It does for the callback endpoint and the callback URI prefix what 6.12.4 says for the notification endpoint. -/
  | treatsCallbackAsNotification
  /-- It compares the value of 3gpp-Sbi-Callback without regard to case. -/
  | comparesCallbackIgnoringCase
  /-- An NF is ready to accept connections on TCP port 80 for "http" URIs and on TCP port 443 for "https" URIs. -/
  | listensOnDefaultPorts
  /-- A specification defines the API with the OpenAPI Specification as its interface definition language. -/
  | definesApiWithOpenApi
  /-- It routes the request towards the SEPP as 6.1.4.3 says for requests to another PLMN whose target NF instance is already chosen. -/
  | routesAsAcrossPlmns
deriving DecidableEq

/-- A request, or an NF to select, to which a node may apply load or overload control information. Empty texts and lists: not known, or none.
* `notification`: it is a notification or callback request; then `uri` is its URI, and `boundTo` all that the Binding Indication of the subscription binds it to, `boundService` the service. Otherwise `boundTo` is all that the target belongs to: its NF instance, NF set, service instance and NF service set. Each is an identifier.
* `boundInstance`: the NF instance of the target.
* `relay`: the FQDN of the SCP or SEPP to which it is sent, or that is a candidate for it.
* `slice`, `dnn`: the S-NSSAI, as JSON, and the DNN that it is for.
From: 29.500 6.3.3.4.4, 29.500 6.4.3.4.5 -/
structure SbiTraffic where
  notification : Bool := false
  uri : String := ""
  boundTo : List String := []
  boundInstance : String := ""
  boundService : String := ""
  relay : String := ""
  slice : String := ""
  dnn : String := ""
deriving DecidableEq

/-- A sort of messages, when priorities are given to messages.
From: 29.500 6.8.4 -/
inductive SbiMessageClass where
  /-- A message of the Multimedia Priority Service or of the Mission Critical Service. -/
  | priorityService
  /-- A message of an emergency call. -/
  | emergencyCall
  /-- A message of none of these services. -/
  | restOfMessages
  /-- A request or response that comes later than the other in the series that completes a procedure. -/
  | laterInProcedure
  /-- A request or response that comes earlier than the other in the same series. -/
  | earlierInProcedure
  /-- A request that updates or ends a session. -/
  | updatesOrEndsSession
  /-- A request that establishes a new session. -/
  | establishesSession
  /-- A request that results in deregistering the user if it fails. -/
  | failureDeregistersUser
  /-- A request of a user who is not registered. -/
  | ofNonRegisteredUser
  /-- A request or response of a mandatory procedure. -/
  | mandatoryProcedure
  /-- A request or response of an optional procedure or of a delay tolerant service. -/
  | optionalOrDelayTolerant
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

/-- Where an NF finds another NF service instance when it cannot take the binding entity of the binding level.
From: 29.500 6.12.1 -/
inductive SbiFallback where
  /-- In the backup NF instance, or the backup NF service instance itself. -/
  | backupInstance
  /-- In the same NF service set. -/
  | sameServiceSet
  /-- An equivalent one in the same NF instance. -/
  | sameInstance
  /-- In an equivalent NF service set of the backup AMF. -/
  | serviceSetOfBackupAmf
  /-- An equivalent one in the backup AMF. -/
  | backupAmf
  /-- In an equivalent NF service set of another NF instance of the NF set. -/
  | serviceSetInTheSet
  /-- An equivalent one in another NF instance of the NF set. -/
  | otherInstanceOfTheSet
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

/-- Something that a node, or an API, can support.
From: 29.500 4.3.1, 29.500 5.1, 29.500 6.1.4.3.1, 29.500 6.4, 29.500 6.7.4.2, 29.500 6.8.1, 29.500 6.10, 29.500 6.12 -/
inductive SbiFeature where
  /-- NF service registration and deregistration at the NRF. -/
  | serviceRegistration
  /-- NF service discovery. -/
  | serviceDiscovery
  /-- NF service authorization. -/
  | serviceAuthorization
  /-- Communication between consumers and producers, direct or through an SCP. -/
  | interServiceCommunication
  /-- TLS. -/
  | tls
  /-- JSON, as the serialization of the application layer. -/
  | json
  /-- At a SEPP, a TLS wildcard certificate for its domain name and the generation of telescopic FQDNs. -/
  | telescopicFqdns
  /-- At a SEPP, the forwarding to the other PLMN of requests from the NFs of its PLMN with the 3gpp-Sbi-Target-apiRoot header. -/
  | targetApiRootTowardsOtherPlmn
  /-- The Subscribe-Notify service operations. -/
  | subscribeNotify
  /-- Overload control based on HTTP status codes, for each NF service or API. -/
  | statusCodeOverloadControl
  /-- Versions of services in the request URI. -/
  | uriVersioning
  /-- The OAuth 2.0 authorization framework with the "Client Credentials" grant type. -/
  | clientCredentialsGrant
  /-- The Capability Negotiation Request and Response across N32. -/
  | n32CapabilityNegotiation
  /-- The Parameter Exchange Request and Response across N32. -/
  | n32ParameterExchange
  /-- The forwarding of messages protected with JOSE over N32. -/
  | n32JoseForwarding
  /-- The 3gpp-Sbi-Message-Priority header. -/
  | messagePriorityHeader
  /-- The stream priority of HTTP/2. -/
  | streamPriority
  /-- Load control with the 3gpp-Sbi-Lci header (LC-H). -/
  | loadControlHeader
  /-- Overload control with the 3gpp-Sbi-Oci header (OLC-H). -/
  | overloadControlHeader
  /-- At an SMF, load control by S-NSSAI and DNN. -/
  | loadControlBySlice
  /-- At an SMF, overload control by S-NSSAI and DNN. -/
  | overloadControlBySlice
  /-- Gzip coding of the content of requests. -/
  | gzipInRequests
  /-- Gzip coding of the content of responses. -/
  | gzipInResponses
  /-- The detection and handling of requests that arrive late. -/
  | lateRequestDetection
  /-- The correlation of messages with a UE identifier. -/
  | ueCorrelation
  /-- The correlation of messages with information on the NF peers. -/
  | peerCorrelation
  /-- Communication through an SCP. -/
  | indirectCommunication
  /-- As an HTTP client, a resource URI whose apiRoot has another authority or deployment-specific string than the request URI. -/
  | differingApiRoot
  /-- At an SCP, indirect communication without delegated discovery: the discovery and selection of an instance from the target set that the request names. -/
  | indirectWithoutDelegatedDiscovery
  /-- At an SCP, the reselection of another target when no binding indication is available, as 23.527 6.5.3 and 6.6.3 say. -/
  | reselectionWithoutBinding
  /-- The authorization of service access with indirect communication, as 33.501 13.4.1.3 says. -/
  | indirectAuthorization
  /-- Message Forwarding Depth Control, with 3gpp-Sbi-Max-Forward-Hops. -/
  | forwardingDepthControl
  /-- At an SCP, the detection of loops with the Via header. -/
  | loopDetectionByVia
  /-- TCP as the transport of HTTP/2, one TCP connection for each HTTP/2 connection. -/
  | tcpTransport
  /-- Messages of the media type multipart/related, with a vendor-specific subtype of 3GPP, whose JSON part refers to the other parts by their Content-ID. -/
  | multipartRelated
  /-- At a SEPP, a configured knowledge of its relationships with other PLMNs, such as roaming. -/
  | plmnRelationships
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
* Connections: `connects connection peer version`: it has a connection to this peer, a host and port; `version` is the version of HTTP, `"2"`. `streamsExhausted connection`: no stream identifier is left. `shutsDownGracefully connection error`: it sends a GOAWAY frame with this error code to shut the connection down gracefully. `receivesShutdown connection`: it receives on this connection a GOAWAY frame with the error code NO_ERROR, by which its peer shuts the connection down gracefully. `closes connection unfinished`: it closes the connection after a GOAWAY frame was sent or received; `unfinished`: how many streams, not above the last one that the frame allows, are still in progress.
  `sendsPing`, `receivesPing`, `acknowledgesPing`. `connectionFails connection handled`: as a server, it detects the failure of the connection; `handled`: it follows the connection error handling of RFC 9113 5.4.1. `pushDisabled connection`: the client has set SETTINGS_ENABLE_PUSH to 0. `pushes connection`: as a server, it pushes a resource.
* Messages received: `finds exchange finding`, `does exchange deed b`: it does this, or it does not. `understands exchange thing values`: what it takes a header to mean, with the things of the table `absences` of `FiveG/Sbi/Bindings.lean`; `["all"]`: everything of that kind; `[]`: nothing is said. `treatsAs exchange status recognized`: as a client, it treats the response as if it had this status code; `recognized`: it recognizes the code received.
* Bindings and selection: `selects exchange selection`: an SCP chooses the target of the request. `rebinds exchange context b`: it uses the Binding Indication of the message from now on for this context. `reselects exchange chosen within backupSupported`: the preferred entity of the Binding Indication of the message is not reachable, and the node takes `chosen`; `within`: the identifiers of the sets or instances among which it looked for it; `backupSupported`: it supports the `backupnf` parameter.
  `callbackPrefix exchange unique`: whether the authority and the prefix of the callback URI in the message identify one consumer service instance, for the node that sent it. `identifiesPeer exchange who`: from an error received for a notification, it takes this authority, or authority and prefix, as the consumer concerned. `availableAgain target`: it considers a failed target as available. `allocatesGroup id`: it allocates a group identifier.
  `assumesInstance exchange last assumed`: the load or overload information received names a service instance without its NF; `last`: the last known NF instance ID of the sender; `assumed`: the one that the node takes. `requestsToken exchange uri`: it requests an access token for the NRF services at this URI, after a message with a 3gpp-Sbi-Nrf-Uri header.
* Retries: `notProcessed exchange`: its request was not processed: the stream is above the last one of a GOAWAY frame, or was reset with REFUSED_STREAM. `limitsRetries most`: the greatest number of times that it sends a request again; `none`: it has no limit. `serversOverloaded disabled`: all the possible servers are overloaded; `disabled`: its retries are disabled.
* URIs: `writes place meant written`: it writes these texts, one except for an array, as this part of a URI. `readsUri written understood`: it takes this part of a URI received to mean this text.
* `ranks first second`: of two messages with these priorities, it takes the first one as having the higher priority. `can capability b`. `defines ruleName headerName`: a specification defines a custom header, with this name for its ABNF rule.
* Decisions: `chooses exchange choice circumstances b`: it does this, or it does not, in these `circumstances`; each is written with whether it holds, and one that is not written is not known. `exchange` is the message that gives the occasion, `0` if there is none. `supports feature b`.
* Load and overload control: `metricChanges overload units advertised`: its load metric, or its overload reduction metric, has changed by so many units since it last told it, and it tells the new value, or not. `appliesControlInfoTo exchange overload traffic b`: it applies the load or overload control information of this message to this traffic, or not; the message has only one element of this information. `reducesRequests metric expected sent`: over some time and for the scope of overload control information with this reduction metric, it would have sent `expected` requests to the overloaded peer, and sent it `sent`.
* Priorities: `takesPriority exchange ofResponse priority`: it treats the request, or the response, of this exchange with this priority. `assignsPriorities first p second q ranked`: it gives the priority `p` to messages of the first class and `q` to those of the second one; `ranked`: messages of priority services and emergency calls are ranked by their own priority.
* `fallsBack signalled available chosen`: it cannot select the binding entity of the binding level of a Binding Indication or Routing Binding Indication, and takes another instance. `signalled`: the names of the parameters that the indication has. `available`: where an instance is available. `chosen`: where it takes one.
* `throttles k requests answers accepts perThousand`: an NF service consumer that uses the client-side adaptive throttling of annex A ends a time window. `k`: the parameter K, in hundredths. `requests`: how many it had to handle. `answers`: the status codes of the responses received. `accepts`: how many requests it counts as accepted. `perThousand`: the probability with which it then rejects a request locally.
From: none, it gathers in one place what 29.500 says can happen to a node -/
inductive SbiAct where
  | configured (node : SbiNode)
  | settled
  | connects (connection : Nat) (peer version : String)
  | streamsExhausted (connection : Nat)
  | shutsDownGracefully (connection error : Nat)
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
  | chooses (exchange : Nat) (choice : SbiChoice) (circumstances : List (SbiCondition × Bool)) (b : Bool)
  | supports (feature : SbiFeature) (b : Bool)
  | metricChanges (overload : Bool) (units : Nat) (advertised : Bool)
  | appliesControlInfoTo (exchange : Nat) (overload : Bool) (traffic : SbiTraffic) (b : Bool)
  | reducesRequests (metric expected sent : Nat)
  | takesPriority (exchange : Nat) (ofResponse : Bool) (priority : Nat)
  | assignsPriorities (first : SbiMessageClass) (p : Nat) (second : SbiMessageClass) (q : Nat) (ranked : Bool)
  | fallsBack (signalled : List String) (available : List SbiFallback) (chosen : SbiFallback)
  | throttles (k requests : Nat) (answers : List Nat) (accepts perThousand : Nat)
  | receivesShutdown (connection : Nat)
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

def SbiCondition.all : List SbiCondition := [.controlPlaneFunction, .aspectSelfContained, .aspectActedUpon, .aspectManaged, .advertisedUriReceived, .operatorPolicyAllows, .expectsPeerToConsume, .insidePlmn, .protectedByOtherMeans, .satisfiedByCache, .proxyApplicable,
  .serverWideOptions, .tlsWithNfs, .bothMethodsInUse, .inResponseToTargetApiRoot, .policyPrefersTargetApiRoot, .telescopicFqdnInUse, .targetApiRootInUse, .isFqdnOfTargetService, .isAuthorityOfCallbackUri, .isAuthorityOfLinkRelation,
  .hplmnResourceAtVplmnSepp, .vplmnResourceAtHplmnSepp, .requestHasTelescopicFqdn, .requestHasTargetApiRoot, .tlsBetweenSepps, .prinsBetweenSepps, .bothSeppsSupportTargetApiRoot, .configuredForIndirect, .usesOtherFunction,
  .offersServices, .definesService, .createsConsumerResource, .readsConsumerResource, .negotiatesFeatures, .apiReturnsFeatures, .accessTokenRequest, .refusedForMissingToken, .refusedForInvalidToken, .refusedForMissingScope,
  .tokenClaimsMissing, .tokenClaimsMismatch, .usesNewToken, .assertionUsed, .sourceMustBeAuthorized, .responseNeedsOtherPriority, .exceptionalCircumstances, .encodingsSupportedInRequests, .encodingsSupportedInResponses,
  .encodingNotSupported, .usesLateDetection, .correlationIsConfigured, .rejectsForOverload, .mitigatesOverload, .clientSendsTooMuch, .sendsToLessLoaded, .loadOfAlternativeKnown, .upstreamIsOverloaded, .betweenAmfAndSmf,
  .subscribesToNotifications, .deliversNotifications, .receivesSubscription, .receivesNotifications, .standaloneNotification, .directCommunication, .callbackAuthorityIsFqdn, .viaIntermediateNf, .consumerInfoReceived,
  .notifiesConsumerDirectly, .callbackRootsReceived, .isIntermediateNf, .isTargetAmf, .callbackIsInterPlmn, .targetInHplmn, .expectsNotificationsFromTarget, .interAmfMobility, .apiSaysOtherwise, .loadControl, .overloadControl,
  .supportsFeature, .sendingConditionsMet, .peerSupportsFeature, .nrfGaveLoadOrCapacity, .aboutCandidateProducers, .aboutNextHops, .toSamePlmnNextHop, .toPeerSepp, .infoIsNewOrChanged, .notYetConveyed, .periodElapsed,
  .validityToRestart, .severalScopesReceived, .overlappingScopes, .controlBySlice, .sliceInfoSent, .wholeLevelIsOverloaded, .storedForSameScope, .storedForSliceOfScope, .moreRecent, .modifiesInfo, .extendsValidity, .reductionIsZero,
  .messageWithoutInfo, .selectsSmfForSlice, .sliceInfoAvailable, .selectedProducerSupportsLcH, .instructedByConsumer, .enforcesOverloadControl, .byStatusCodes, .byOverloadInfo, .byRejecting, .byDiverting, .diversionPossible,
  .priorityUser, .emergencyService, .regulationOrPolicyProtectsIt, .otherRequestsSuffice, .overloadReported, .toSameScope, .requestThrottled, .messageIsResponse, .timerExtensionAccepted, .withinPeriodOfValidity, .sentOverloadInfo,
  .registersAtNrf, .answersDiscovery, .producerSupportsFeature, .hasLoadOrCapacity, .hasConnectionToPeer, .contextsStoredOutside, .instancesShareContexts, .serviceNamedForNotifications, .peerIsAmf, .peerBelongsToSet,
  .peerHasBackupAmf, .callbackNrfUriReceived, .consumerHasChanged, .sendsToOtherAmf, .statusChangeNotified, .errorReceived, .linkFailed, .deregistrationNotified, .bindingLevelEntityChanged, .hasBeenReplaced, .awareOfPeerChange,
  .newPeerKnown, .chosenWithinSetOrBackup, .bindingInfoAvailable, .supportsBinding, .defaultNotification, .replacesAuthority, .newPortAndPrefixAvailable, .uriReplaced, .memberOfSet, .notificationForPeer, .resourceUpdateForPeer,
  .updateOfResource, .notificationOfService, .tookContextsOver, .comesFromOtherAmfSet, .handlesRewrittenUri, .explicitSubscription, .establishesService, .sendsServiceRequest, .sendsNotificationResponse, .sendsNotificationRequest,
  .notificationBindingRestricted, .requestForResource, .targetUnavailable, .selectionInfoProvided, .nonBackwardCompatibleChange, .newMandatoryFeature, .apiDefinesResources, .representsConsumer, .negotiationDesired, .answersGet,
  .featureSupported, .relatesToFeature, .subordinateResource, .customOperationOfResource, .notificationOfSubscription, .laterOperationOfTheApi, .consumerFeaturesInNrf, .apiAsksForFeaturesInNotification, .unknownElementReceived,
  .newNegotiationResult, .registersService, .registersDefaultSubscription, .definesInformationElement, .apiIsFrozen, .addsQueryParameter, .addsSeveralQueryParameters, .wantsNewQueryParameter, .supportCanBeKnown,
  .usedParameterOfUnknownSupport, .featuresReturned, .parameterBreaksOldProducers, .supportKnown, .requestResponseOperation, .subscribeOrUnsubscribe, .notifyOperation, .localConfigurationAllows, .tokenRequested, .tokenReceived,
  .operationNeedsOwnScope, .moreScopesMightBeNeeded, .messageBetweenSepps, .joseNegotiated, .indirectCommunication, .assertionReceived, .subscriptionAlreadyExists, .subscriptionFitsSource, .requestAccepted,
  .refusedWithBearerChallenge, .usesMessagePriority, .streamPriorityReceived, .definesPriorities, .mpsOrMcx, .priorityEstablishmentCause, .prioritySubscription, .ownPriorityKnown, .sendsRequests, .usesStreamPriority,
  .responseReceived, .requestReceived, .throttlesForOverload, .actsAsServer, .relaysRequest, .relaysResponse, .marksWithDscp, .wantsToKnowEncodings, .acceptEncodingReceived, .notifEncodingReceived, .detectsLateRequests,
  .timesReceived, .processingContinues, .timedOutAtClient, .refusedForTimeout, .upstreamResourcesCreated, .supportsCorrelation, .ueIdentifierReceived, .choosesUeIdentifier, .correlationInfoReceived, .initiatesDiscovery,
  .sendsToAlternative,
  .scpKnown, .scpPrefixConfigured, .colocatedWithScp, .delegatedDiscovery, .tlsWithScp, .callbackPrefixReceived, .targetUnknown, .responseMayBeCached, .pseudoTargetReceived, .delegatesToNextScp,
  .targetNotYetSelected, .addressesNextScp, .initiatesTargetDiscovery, .indicatedNrfReceived, .unsupportedFactorReceived, .rejectsTheRequest, .selectionRequired, .preferredVersionsReceived, .delegatesReselection,
  .targetsExistingContext, .setSelected, .onlySetSelected, .reselectsItself, .needsProducerFeatures, .targetUriChanged, .peerReselected, .callbackHeaderReceived, .noProfileForVersion, .noProducerWithFeatures,
  .noProducerFound, .nrfNotReachable, .nrfFailedDiscovery, .nrfRejectedDiscovery, .noTargetReachable, .encBlockIndexReceived, .hopsExhausted, .ownNameInVia, .tokenInfoMissing, .nrfRefusedToken,
  .tokenLacksScopes, .depthControlEnabled, .loopDetectionEnabled, .noRetryReceived, .rejectedForResources, .retransmissionInfoReceived, .serverNamesNextHop, .serverNamesHttpServer, .viaNamesNextHop,
  .redirectsToOtherTarget, .otherNfInstance, .redirectedToOtherTarget, .pathOfLocationDiffers, .redirectedToOtherRelay, .resendsTheRequest, .validTokenAvailable, .scopeMatches, .serviceScopeMatches,
  .audienceMatches, .restrictionsMatch, .tokenExpired, .tokenHasServiceScopeOnly, .tokenIsInstanceSpecific, .reselectionMayApply, .servesSeveralNetworks, .accessScopeReceived, .otherScopesReceived,
  .newTokenRequired, .matchingTokenCached, .tokenHasPartOfScopes, .producerRequiresMissingScope, .someScopesNotAllowed, .notAuthorizedOtherwise, .grantsRestrictedToken, .otherScopeNotGranted,
  .requiredScopesGranted, .accessTokenHeaderReceived, .sentTokenOfConsumer, .sentOwnToken, .sentNoToken, .repeatsTheRequest, .repeatFailed, .requestsNewToken, .betweenPlmns, .targetSelected, .inTargetPlmn,
  .addressOfTargetGiven, .receivedFromPeerSepp, .scpNotReachable, .changesResourceInResponse, .consumerCanAlsoProduce, .givesSubscription, .answersSubscription, .givesCallbackResource, .callbackUpdatesBinding,
  .bindingReceived, .bindingStored, .newBindingReceived, .resourceOwnerChanged, .subscriptionIdChanged, .storedUriAvailable, .storedUriUnreachable, .alternativeInBoundEntity, .boundEntityAvailable,
  .onlyOneInstanceCanServe, .receiverSupportsNoRedundancy, .ownerIsInASet, .ownerHasServicePersistence, .servesByDifferentSets, .bindingForSeveralContexts, .groupBindingSupported, .createsContext,
  .updatesGroupBinding, .severalContextsShareIt, .bindingForOtherServices, .bindingForSubscriptionChanges, .bindingForNotifications, .smfServiceOfSameSession, .amfServiceOfSameUe, .bindingInProfile,
  .targetsSpecificInstance, .bindingNamesAService, .bindingHasChanged, .createsResourceAndSubscription, .keepsCache, .consumesNotifications, .hopLimitReceived, .scpApiRootReceived, .registersNoPort]
instance : Packs SbiCondition := ⟨fun c => pack (placeIn SbiCondition.all c), fun o => (SbiCondition.all[FiveG.Gtpu.valueOf o]?).getD .controlPlaneFunction⟩
def SbiChoice.all : List SbiChoice := [.interactsThroughServices, .keepsServiceIndependent, .usesAdvertisedUri, .usesTls, .connectsToServerOrProxy, .connectsByAuthority, .connectsByOtherHeadersOrContent, .usesBothTlsMethods, .formsTelescopicFqdn,
  .appliesIndirectRouting, .routesByTelescopicFqdnOnly, .forwardsAsIsOnEstablishedTls, .usesHttpsToPeerSepp, .offersSeveralServices, .hasSeveralOperations, .communicatesIndirectly, .hasOwnConnectionAsClient, .actsAsHttpServer,
  .givesCallbackUri, .specifiesItAsStandalone, .resolvesWithDns, .givesDefaultCallbackUri, .bodyFollowsConsumerInfo, .adaptsCallbackRootToThePlmn, .changesCallbackRoot, .forwardsConsumerInfoToTargetAmf, .terminatesSubscription,
  .keepsSendingNotifications, .selectsByLoadOrCapacity, .includesControlHeader, .leavesInfoOutForLackOfSupport, .sendsMessageOnlyForInfo, .ignoresControlHeader, .balancesByMostRecentLoad, .advertisesOwnControlInfo,
  .putsInfoInOuterN32Message, .conveysChangeInTime, .conveysOverloadInfo, .handlesEachInfoAlone, .appliesFinerScope, .includesFullSet, .sendsInfoForWholeLevel, .ordersByTimestamp, .overwritesStoredInfo, .updatesOverloadTimestamp,
  .considersPeerOverloaded, .considersOverloadEnded, .restartsValidityTimer, .measuresLoadAgainstSliceResources, .appliesSliceOverloadInfo, .subscribesToLoadAtNrf, .reducesRequestsToItsServices, .prefersPriorityUsers,
  .performsOverloadControl, .abatesTraffic, .divertsRatherThanThrottles, .abatesByMessagePriority, .throttlesPriorityRequest, .monitorsRejectedTraffic, .improvesAcceptedRate, .detectsRedirectionLoops, .redirectsToThisEntity,
  .treatsAsRejectedByDestination, .throttlesMessage, .usesLossAlgorithm, .asksByReductionPercentage, .extendsRegistrationTimers, .indicatesSupportToNrf, .indicatesSupportToConsumer, .givesLoadOrCapacity,
  .usesTransportCongestionControl, .becomesStateless, .storesOwnDataInUdr, .deploysInstancesInASet, .groupsInstancesInServiceSet, .groupsSeveralSets, .givesGuamiOrBackupAmf, .namesServiceForNotifications, .namesServiceOfTheNrf,
  .givesCallbackNrfUri, .discoversOthersOfTheSet, .discoversWithCallbackNrfUri, .usesEndpointOfSameService, .usesEndpointOfNfProfile, .subscribesToAmfStatus, .noticesPeerChange, .redirectsToNewPeer, .selectsNewPeer,
  .reselectsByBinding, .reselectsWithoutBinding, .usesDefaultNotificationUri, .rewritesCallbackUri, .reusesOldPortAndPrefix, .replacesApiRoot, .keepsUsingNewUri, .handlesRedirectsOrRejects, .acceptsFromAnyOfTheSet,
  .givesNewCallbackUri, .updatesOrReplacesSubscription, .updatesByServiceRequest, .givesBindingIndication, .givesUpdatedBinding, .givesBackupAmf, .returnsNewResourceUri, .reselectsByProvidedInfo, .upgradesApiVersion,
  .negotiatesPerApi, .hasFeaturesAttribute, .hasFeaturesInRequestAndResponse, .putsFeaturesInOutermostStructure, .omitsWhatNeedsTheFeature, .usesElementOfFeature, .mandatesElementOfFeature, .appliesNegotiatedFeatures,
  .takesCommonFeaturesWithNrf, .givesFeaturesInNotification, .ignoresUnknownElement, .usesFeatureNotNegotiated, .registersAllFeatures, .isExtensibleByVendors, .definesNewQueryParameter, .definesFeatureForParameters,
  .definesSingleFeature, .checksSupportFirst, .isReadyForUnfilteredResult, .derivesUnsupportedParameters, .checksBackwardCompatibility, .usesParameterAnyway, .usesOAuth, .issuesBearerTokens, .validatesTokenBeforeAccess,
  .requiresServiceNameOnly, .requiresServiceNameAndOperationScope, .findsScopesInProducerProfile, .decidesByLocalConfiguration, .followsApplicationLayerSecurity, .protectsWithJose, .authenticatesWithAssertion, .verifiesAssertion,
  .followsDccfProcedure, .targetsExistingSubscription, .modifiesSubscriptionForSource, .extendsExpiryOrRepeats, .considersSourceAuthorized, .repeatsWithNewToken, .usesStreamPriorityMechanism, .usesHeaderForPriority,
  .processesAsWithoutStreamPriority, .definesThemConsistently, .keepsHighPrioritiesRare, .usesSameValuesOnAllSbis, .blocksLowerPriorities, .selectsValueOfPriorityService, .ranksByOwnPriority, .prioritisesRequests,
  .mapsValueToWeight, .handlesResponseByPriority, .handlesRequestByPriority, .throttlesByMessagePriority, .throttlesByStreamPriority, .setsStreamPriority, .selectsRouteByPriority, .ordersRelayedMessages, .marksMessages,
  .hasConnectionPerDscp, .keepsOneDscpOnConnection, .choosesConnectionByPriority, .sendsOptions, .learnsFromAcceptEncoding, .learnsFromNotifEncoding, .isNtpSynchronized, .appliesLateDetection, .checksTimeout, .checksTimeoutAgain,
  .rejectsOrDrops, .releasesUpstreamResources, .storesUeIdentifier, .followsSecurityForIdentifier, .forbidsIdentifier, .copiesCorrelationInfo,
  .takesScpPrefixAsEmpty, .delegatesDiscoveryToUnknownScp, .keepsSecurityOfDirectCommunication, .usesPlainHttpWithScp, .sendsThroughAnotherScp, .followsGeneralRouting, .routesByKnownScp, .routesThroughInterceptingScp,
  .connectsToTargetThroughInterceptingScp, .setsUpSeparateConnections, .followsConnectionManagement, .distinguishesCacheObjectsByKey, .selectsServerInstance, .leavesSelectionToNextScp, .selectsTarget,
  .usesIndicatedNrf, .selectsWithoutNrf, .passesFactorToNrf, .rejectsUnsupportedFactor, .selectsRequestedMajorVersion, .registersDefaultSubscriptions, .usesConfiguredNotificationTypes, .discoversDefaultSubscriptions,
  .selectsEndpointByNotificationType, .reselectsNotificationTarget, .usesBindingOfDefaultSubscription, .reselectsByBindingOrFactors, .fetchesEndpointOfNewConsumer, .discoversAndSelectsItself,
  .followsFeatureNegotiation, .treatsRequestAsCallback, .tellsWhichHopFailed, .sendsByAnotherPath, .considersRequestUnservable, .retriesAtAnyServer, .tellsWhetherScpRetried, .decidesRetryByResponseInfo,
  .takesServerHeaderForOrigin, .rulesOutTheRelayAsOrigin, .forwardsErrorUnmodified, .followsRedirectionToNewTarget, .forwardsRedirection, .sendsToNewTargetItself, .sendsThroughIndicatedRelay,
  .ignoresLocationHeader, .usesApiRootOfIndicatedRelay, .looksForItselfInVia, .checksHopsLeft, .followsIndirectAuthorization, .includesTokenOfEarlierResponse, .takesTokenAsValid, .determinesScopeByHeader,
  .determinesScopeByProducerProfile, .requestsIntersectionOfScopes, .requestsOtherScopes, .reusesAvailableToken, .takesPartialTokenAsValid, .requestsTokenForRequest, .grantsTokenForAllowedScopes,
  .indicatesAllowedScope, .failsForOtherScope, .storesTokenOfResponse, .forwardsTheRefusal, .deletesRefusedToken, .repeatsWithoutTheToken, .repeatsWithTheSameToken, .repeatsWithTokenOfNrf, .considersErrorInformation,
  .includesTokenForAnyInstance, .reselectsWithinTheSet, .followsSelectionWithoutDelegation, .followsAuthorizationWithDelegation, .routesAsWithAnScp, .routesAsBetweenScps, .choosesSeppByTargetNetwork,
  .selectsAlternativeScp, .routesToTargetAsUsual, .storesBinding, .keepsStoredBinding, .deletesOldBinding, .addressesStoredUri, .addressesInstanceOfBoundEntity, .selectsBoundEntity, .considersExclusivelyBound,
  .givesOneBindingForSeveral, .updatesBindingAtEachRoot, .selectsByBinding, .usesBindingForOtherService, .registersBindingInProfile, .fetchesBindingFromProfile, .updatesBindingInProfile, .sendsToBoundConsumer,
  .looksUpEndpointAtServiceLevel, .derivesAlternativeUri, .bindsResourceAndSubscriptionAlike, .treatsCallbackAsNotification, .comparesCallbackIgnoringCase, .listensOnDefaultPorts, .definesApiWithOpenApi, .routesAsAcrossPlmns]
instance : Packs SbiChoice := ⟨fun c => pack (placeIn SbiChoice.all c), fun o => (SbiChoice.all[FiveG.Gtpu.valueOf o]?).getD .interactsThroughServices⟩
def SbiFeature.all : List SbiFeature := [.serviceRegistration, .serviceDiscovery, .serviceAuthorization, .interServiceCommunication, .tls, .json, .telescopicFqdns, .targetApiRootTowardsOtherPlmn, .subscribeNotify, .statusCodeOverloadControl, .uriVersioning,
  .clientCredentialsGrant, .n32CapabilityNegotiation, .n32ParameterExchange, .n32JoseForwarding, .messagePriorityHeader, .streamPriority, .loadControlHeader, .overloadControlHeader, .loadControlBySlice, .overloadControlBySlice,
  .gzipInRequests, .gzipInResponses, .lateRequestDetection, .ueCorrelation, .peerCorrelation,
  .indirectCommunication, .differingApiRoot, .indirectWithoutDelegatedDiscovery, .reselectionWithoutBinding, .indirectAuthorization, .forwardingDepthControl, .loopDetectionByVia, .tcpTransport, .multipartRelated, .plmnRelationships]
instance : Packs SbiFeature := packsIn SbiFeature.all .serviceRegistration
def SbiMessageClass.all : List SbiMessageClass := [.priorityService, .emergencyCall, .restOfMessages, .laterInProcedure, .earlierInProcedure, .updatesOrEndsSession, .establishesSession, .failureDeregistersUser, .ofNonRegisteredUser, .mandatoryProcedure, .optionalOrDelayTolerant]
instance : Packs SbiMessageClass := packsIn SbiMessageClass.all .priorityService
instance : Packs SbiFallback := packsIn [.backupInstance, .sameServiceSet, .sameInstance, .serviceSetOfBackupAmf, .backupAmf, .serviceSetInTheSet, .otherInstanceOfTheSet] .sameInstance
instance : Packs SbiNode where
  pack n := join [pack n.kind, pack n.nfType, pack n.instanceId, pack n.fqdn, pack n.network, pack n.represents, pack n.detectsDuplicates, pack n.judged]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7⟩
instance : Packs SbiTarget where
  pack t := join [pack t.nfInstance, pack t.nfSet, pack t.serviceInstance, pack t.serviceSet]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs SbiSelection where
  pack s := join [pack s.chosen, pack s.reselected, pack s.used, pack s.readsSelectionInfo]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs SbiTraffic where
  pack t := join [pack t.notification, pack t.uri, pack t.boundTo, pack t.boundInstance, pack t.boundService, pack t.relay, pack t.slice, pack t.dnn]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7⟩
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
    | .holds c b => join [form 27, pack c, pack b]
    | .pseudoHeaders f => join [form 28, pack f]
    | .advertises u => join [form 29, pack u]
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
    | 26 => .sameContextAs (part l 1)
    | 27 => .holds (part l 1) (part l 2)
    | 28 => .pseudoHeaders (part l 1)
    | _ => .advertises (part l 1)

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
  | .shutsDownGracefully .. => "SBI goes away"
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
  | .chooses .. => "SBI chooses"
  | .supports .. => "SBI supports"
  | .metricChanges .. => "SBI metric changes"
  | .appliesControlInfoTo .. => "SBI applies control information"
  | .reducesRequests .. => "SBI reduces requests"
  | .takesPriority .. => "SBI takes priority"
  | .assignsPriorities .. => "SBI assigns priorities"
  | .fallsBack .. => "SBI falls back"
  | .throttles .. => "SBI throttles"
  | .receivesShutdown _ => "SBI receives GOAWAY"

def SbiAct.data : SbiAct → Octets
  | .configured n => pack n
  | .settled => []
  | .connects c p v => join [pack c, pack p, pack v]
  | .streamsExhausted c | .sendsPing c | .receivesPing c | .acknowledgesPing c | .pushDisabled c | .pushes c | .notProcessed c | .receivesShutdown c => pack c
  | .shutsDownGracefully c n | .closes c n | .ranks c n => join [pack c, pack n]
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
  | .chooses e c g b => join [pack e, pack c, pack g, pack b]
  | .supports f b => join [pack f, pack b]
  | .metricChanges o n b => join [pack o, pack n, pack b]
  | .appliesControlInfoTo e o t b => join [pack e, pack o, pack t, pack b]
  | .reducesRequests m a b => join [pack m, pack a, pack b]
  | .takesPriority e r p => join [pack e, pack r, pack p]
  | .assignsPriorities a p b q r => join [pack a, pack p, pack b, pack q, pack r]
  | .fallsBack g a c => join [pack g, pack a, pack c]
  | .throttles k r l a p => join [pack k, pack r, pack l, pack a, pack p]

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
  | "SBI goes away" => let l := l (); some (.shutsDownGracefully (part l 0) (part l 1))
  | "SBI closes" => let l := l (); some (.closes (part l 0) (part l 1))
  | "SBI sends PING" => some (.sendsPing (unpack o))
  | "SBI receives PING" => some (.receivesPing (unpack o))
  | "SBI acknowledges PING" => some (.acknowledgesPing (unpack o))
  | "SBI receives GOAWAY" => some (.receivesShutdown (unpack o))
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
  | "SBI chooses" => let l := l (); some (.chooses (part l 0) (part l 1) (part l 2) (part l 3))
  | "SBI supports" => let l := l (); some (.supports (part l 0) (part l 1))
  | "SBI metric changes" => let l := l (); some (.metricChanges (part l 0) (part l 1) (part l 2))
  | "SBI applies control information" => let l := l (); some (.appliesControlInfoTo (part l 0) (part l 1) (part l 2) (part l 3))
  | "SBI reduces requests" => let l := l (); some (.reducesRequests (part l 0) (part l 1) (part l 2))
  | "SBI takes priority" => let l := l (); some (.takesPriority (part l 0) (part l 1) (part l 2))
  | "SBI assigns priorities" => let l := l (); some (.assignsPriorities (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
  | "SBI falls back" => let l := l (); some (.fallsBack (part l 0) (part l 1) (part l 2))
  | "SBI throttles" => let l := l (); some (.throttles (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
  | _ => none

instance : Said SbiAct := ⟨SbiAct.words, SbiAct.data, SbiAct.ofWords⟩

/-- A message on its way between two nodes. -/
def travels (number time : Nat) (sender receiver : String) (m : SbiMessage) : Event := .packet ⟨number, time, "sbi", sender, receiver, pack m, none⟩
def asks (number time : Nat) (client server : String) (exchange : Nat) (r : Http.Request) (facts : List SbiFact := []) (relays : Option Nat := none) : Event := travels number time client server ⟨exchange, .request r, facts, relays⟩
def answers (number time : Nat) (server client : String) (exchange : Nat) (r : Http.Response) (facts : List SbiFact := []) (relays : Option Nat := none) : Event := travels number time server client ⟨exchange, .response r, facts, relays⟩

/-! What is said is read back as it was said. -/

example : ∀ a ∈ ([.configured { kind := .sepp, nfType := "SEPP", instanceId := "i", fqdn := "f", network := "123-45", represents := ["a", "b"], detectsDuplicates := true, judged := false }, .settled, .connects 1 "a:80" "2", .streamsExhausted 1, .shutsDownGracefully 1 2, .closes 1 3,
    .sendsPing 1, .receivesPing 2, .acknowledgesPing 3, .connectionFails 1 true, .pushDisabled 1, .pushes 1, .understands 1 "é" ["a", ""], .treatsAs 1 400 true, .selects 1 ⟨⟨"a", "b", "c", "d"⟩, true, ["e"], false⟩, .rebinds 1 ⟨"a", ⟨"b", "", "", ""⟩, "c", "d"⟩ true,
    .reselects 1 "a" ["b"] true, .callbackPrefix 1 true, .identifiesPeer 1 "a", .availableAgain "a", .allocatesGroup "a", .assumesInstance 1 "a" "b", .requestsToken 1 "a", .notProcessed 1, .limitsRetries (some 3), .limitsRetries none, .serversOverloaded true,
    .writes .formBody ["a", "b"] "c", .readsUri "a" "b", .ranks 0 5, .defines "a" "b", .supports .peerCorrelation true, .metricChanges true 300 false, .reducesRequests 20 100 80, .takesPriority 1 true 24,
    .appliesControlInfoTo 1 true { notification := true, uri := "a", boundTo := ["b", "c"], boundInstance := "d", boundService := "e", relay := "f", slice := "g", dnn := "h" } true, .assignsPriorities .priorityService 1 .optionalOrDelayTolerant 2 true,
    .fallsBack ["nfset"] [.sameInstance, .otherInstanceOfTheSet] .otherInstanceOfTheSet, .throttles 150 5 [200, 503] 1 583] : List SbiAct), SbiAct.ofWords a.words a.data = some a := by decide +kernel
example : SbiAct.ofWords (SbiAct.receivesShutdown 4).words (SbiAct.receivesShutdown 4).data = some (.receivesShutdown 4) := by decide +kernel
example : ∀ c ∈ SbiChoice.all, SbiAct.ofWords "SBI chooses" (SbiAct.chooses 7 c [(.controlPlaneFunction, true), (.sendsToAlternative, false)] true).data = some (.chooses 7 c [(.controlPlaneFunction, true), (.sendsToAlternative, false)] true) := by decide +kernel
example : ∀ c ∈ SbiCondition.all, (unpack (pack (SbiFact.holds c true)) : SbiFact) = .holds c true := by decide +kernel
example : ∀ d ∈ SbiDeed.all, SbiAct.ofWords "SBI does" (SbiAct.does 7 d true).data = some (.does 7 d true) := by decide +kernel
example : ∀ f ∈ ([.communication .delegated, .selectionAtScp, .callback "a" 2, .eventNotification, .createsSubscription, .givesCallback "a", .forSubscription 1, .factor "a" "b", .known "a" "b", .networkFromConfiguration, .retryOf 1, .toAlternative, .firstServerOverloaded true,
    .updatesSeveral, .exclusive, .receiverKnowsNoRedundancy true, .updatedBinding, .excludes "a" "b", .tlsWithTargetHeader, .fromCache, .createdElsewhere, .redirectsTo .sepp, .selected, .selectionInTargetNetwork, .overloaded, .intermediate, .sameContextAs 3, .pseudoHeaders [(":path", "/a"), ("b", "")], .advertises "a"] : List SbiFact), (unpack (pack f) : SbiFact) = f := by decide +kernel
example : ∀ f ∈ ([.methodUnknownToApi, .noSuchResource, .methodNotForResource ["a"], .notCompliant, .unknownElements, .unsupportedFormat, .unsupportedPatch ["a"], .bothPatchDocuments "a", .patchHasUnknown true, .tooLarge, .alreadyExists "a", .loop, .excessiveTraffic, .unsupportedQuery ["a"] true,
    .failure "a" ["b"], .noCodeApplies true, .duplicate, .wrongFixedPath] : List SbiFinding), (unpack (pack f) : SbiFinding) = f := by decide +kernel
example : ∀ c ∈ ([.processesHeader "a" true, .cacheDirective "a", .processesStatus ⟨414, "GET", true, true, true, true⟩, .processesDetails ⟨1, "a", false, false, false, false⟩, .generatesStatus ⟨1, "a", false, false, false, false⟩, .forwardsStatus 5, .handlesErrors true, .serverPush,
    .requestResponse, .connectionsToPeer 2, .gracefulShutdown, .testsConnection true, .pingIsConfigurable, .sendsNewOptional] : List SbiCapability), (unpack (pack c) : SbiCapability) = c := by decide +kernel
example : (unpack (pack (Http.Message.request ⟨"GET", ["a", ""], some "q", [("h", "v")], [1, 2]⟩)) : Http.Message) = .request ⟨"GET", ["a", ""], some "q", [("h", "v")], [1, 2]⟩ := by decide +kernel
example : (unpack (pack (Http.Message.response ⟨200, [("h", "v")], [1, 2]⟩)) : Http.Message) = .response ⟨200, [("h", "v")], [1, 2]⟩ := by decide +kernel

end FiveG.Sbi
