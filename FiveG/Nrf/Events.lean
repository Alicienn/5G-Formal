import FiveG.Sbi.Events

/-! What can happen at an NRF and around it, beside the messages and acts of `FiveG/Sbi/Events.lean`: the circumstances that a node knows, the decisions that it takes, and the operations that it uses (29.510).

A course of events about the NRF is one of the service based interfaces: nodes are told with `SbiAct.configured`, an NRF with the NF type "NRF", an SCP and a SEPP with their kind; requests and responses are messages of `FiveG/Sbi/Events.lean`, with their facts. The acts below are added to them, in lines `inside` whose words begin with `NRF`; the rules on HTTP do not see them.

What is said between nodes in the facts `known thing value` has these things, beside those of `FiveG/Sbi/Events.lean`:
* for requests: `"latest entity tag"`, given by the NRF for the resource; `"callback URI of another subscription"`; `"nrfDiscApiUri"`, received with the NF instance; `"NRF Set ID"`; `"target network"`, the network of the NF instances, as in `SbiNode`; `"authority of the next hop NRF"`; `"identity given by the holding NRF"`, of a subscription; `"greatest limit"`, `"greatest max-payload-size"` and `"greatest max-payload-size-ext"`, what the NRF can handle; `"number of an unsupported format feature"`, of the discovery service; `"service instance that becomes a canary"`;
* for responses: `"attribute added or changed by the NRF"`; `"new heart-beat interval"`, in seconds, not yet told to the NF; `"entity tag of the profile"`, before the request; `"validity time assigned"`; `"URI of a matching instance"`; `"available shared data ID"`, `"unknown shared data ID"`; `"custom or vendor-specific attribute stored"`, of the instances found; `"ignored query parameter"`; `"scope granted"`, when it is known; `"earlier entity tag of the list"`, given before for the list of NF instances; `"URI given before for the same page"`; `"URI of the producer endpoint"`, each URI to which an SCP that redirects to another SCP may send the client: the target URI of the request, or another one of the endpoint of the producer; `"missing parameter"`, that the NRF needs to authorize a token request; `"claim that the NRF provides"`, the name of each claim that the NRF supports giving in tokens; `"network of the consumer"`, `"network of the producer"`, written as in `SbiNode`, for a token;
* for token requests: `"access token URI of the home NRF"`, received from the NSSF of the home PLMN; `"source NF instance"`, of the source NF or of the ML model consumer on whose behalf the token is asked; `"S-NSSAI of the target PLMN"`, each S-NSSAI of the target PLMN that corresponds to one of the requester, written as in the request; `"vendor of the ML model consumer"`, its vendor ID, when the MTLF knows it. Answers to bootstrapping: `"service of the NRF"`, each service that the NRF supports. -/
namespace FiveG.Nrf
open FiveG.NrRlc (Octets placeIn)
open FiveG.Gtpu (Packs pack unpack packsIn join partsOf part Said)
open FiveG.Sbi

/-! ## Operations -/

/-- The operations of the services of the NRF, one for each kind of request that the text tells apart. The registration of a resource and its replacement are one, because their requests are the same.
From: 29.510 5.2.2.1, 29.510 5.3.2.1, 29.510 5.4.2.1, 29.510 5.5.2.1 -/
inductive NrfOp where
  /-- Registration, or complete replacement, of the profile of an NF instance. -/
  | putProfile
  /-- Update of a part of a profile. -/
  | updateProfile
  /-- Update of a profile that shows that the NF is operative. -/
  | heartBeat
  /-- Removal of a profile. -/
  | deregister
  /-- Registration, or complete replacement, of shared data. -/
  | putSharedData
  /-- Update of a part of shared data. -/
  | updateSharedData
  /-- Removal of shared data. -/
  | deregisterSharedData
  /-- Creation of a subscription to the status of NF instances, or to changes of shared data. -/
  | subscribe
  /-- Update of the validity time of such a subscription. -/
  | updateSubscription
  /-- Removal of such a subscription. -/
  | unsubscribe
  /-- Notification to a subscriber. -/
  | notifyStatus
  /-- Retrieval of the list of the NF instances registered. -/
  | listInstances
  /-- OPTIONS request for the capabilities of the NRF. -/
  | checkCapabilities
  /-- Retrieval of one profile. -/
  | retrieveProfile
  /-- Retrieval of shared data by their identity. -/
  | retrieveSharedData
  /-- Retrieval of several shared data. -/
  | retrieveSharedDataList
  /-- Discovery of NF instances. -/
  | discover
  /-- Retrieval of the SCP domain routing information. -/
  | getRoutingInfo
  /-- Creation of a subscription to its changes. -/
  | subscribeRoutingInfo
  /-- Notification of a change of it. -/
  | notifyRoutingInfo
  /-- Removal of such a subscription. -/
  | unsubscribeRoutingInfo
  /-- Request for an access token. -/
  | getToken
  /-- Request for the key that validates a token. -/
  | retrieveKey
  /-- Request for the bootstrapping information. -/
  | bootstrap
deriving DecidableEq

/-! ## Circumstances -/

/-- A circumstance that a node knows when it sends a message or takes a decision. It is given with whether it holds; what is not given is not known.
From: 29.510 5, 29.510 6.1, 29.510 6.3, 29.510 6.4, 29.510 D -/
inductive NrfCondition where
  /-- The NF instances concerned are, or are looked for, in another PLMN or SNPN than the one of the consumer. -/
  | targetInOtherNetwork
  /-- The consumer cannot tell in which PLMN the NF instances are, as when it knows the UE by its GPSI only. -/
  | targetNetworkUnknown
  /-- The heart-beat changes no attribute of the profile that is stored. -/
  | nothingModified
  /-- The NRF belongs to an NRF set, whose instances share the same context data. -/
  | nrfInSet
  /-- An earlier discovery result gave the NF instances in a map, by their identities, without their profiles. -/
  | instancesFoundInMap
  /-- The request goes to the very NRF that holds the profiles. -/
  | sentToTheHoldingNrf
  /-- It is about the SCP domain routing information of the SCPs registered in the producer NRF alone, not about that of the whole network. -/
  | localRouting
  /-- The sender supports that an NF producer is selected in the target domain, with or without delegated discovery. -/
  | selectionAtTargetSupported
  /-- The NF type of the instance is not defined by 3GPP, or not by this version of the API. -/
  | customNfType
  /-- The feature "Shared-Data-Registration" is supported. -/
  | sharedRegistrationSupported
  /-- The NF instance, or one of its service instances, is put in Canary Release condition: it is meant for a part of the traffic only. -/
  | canaryCondition
  /-- The resource with this identity, a profile or shared data, exists in the NRF when the request comes. -/
  | alreadyRegistered
  /-- What the request asks for was done. -/
  | succeeded
  /-- There is an error in the JSON body of the request, or in its query parameters. -/
  | encodingError
  /-- The profile has identities of shared data that the NRF does not know. -/
  | unknownSharedDataIds
  /-- The shared data are configured in the NRF by operation and maintenance, not registered by the NFs. -/
  | sharedDataConfiguredLocally
  /-- An error inside the NRF prevents it from doing what is asked. -/
  | internalError
  /-- The NF instance, the shared data or the subscription that the request names is not in the database of the NRF. -/
  | resourceUnknown
  /-- The requesting NF has no write access to the shared data, as when they are shared within an NF set that it does not belong to. -/
  | writeAccessRefused
  /-- The consumer is not allowed to obtain what it asks for: the list, the profile, or the services of this NF type. -/
  | accessRefused
  /-- The If-Match header has another entity tag than the one that the NRF has for the resource. -/
  | entityTagOutdated
  /-- The request has no precondition, and conflicts in another way with what is stored, as when it changes an attribute that does not exist. -/
  | otherConflict
  /-- What the consumer says of itself in the request, such as its NF type, does not match its public key certificate. -/
  | identityMismatch
  /-- The request cannot be satisfied, for whatever reason. -/
  | requestFails
  /-- An intermediate NRF does not have enough information to find the NRF to which the request has to go on. -/
  | nextHopUnknown
  /-- The consumer does not take the notification URI for a valid one: it belongs to none of its subscriptions. -/
  | callbackUnknown
  /-- The receiver of the request sends its client to another instance of the service. -/
  | redirects
  /-- No NF instance satisfies the criteria of the query. -/
  | nothingMatches
  /-- No SCP domain is registered: in the network or, for local information, in the producer NRF. -/
  | noScpDomain
  /-- The NRF has data on the instance that only instances of its NF type have. -/
  | typeSpecificDataStored
  /-- The NRF supports the indication of the query parameters that were ignored. -/
  | ignoredIndicationSupported
  /-- The NRF of the target domain prefers, by its policy, that the producer is selected in its domain. -/
  | selectionHerePreferred
  /-- By the policy of the operator, information needed to authorize the request, such as the S-NSSAIs of the requester, is not in it. -/
  | informationMissing
  /-- The NRF knows, by bootstrapping or configuration, that the NRF of the home PLMN requires an OAuth 2.0 token for this service. -/
  | tokenRequiredByHome
  /-- The consumer learns by other means, such as documentation of the deployment, when a token expires. -/
  | expiryKnownOtherwise
  /-- By the policy of the operator, the NRF does not have enough information to satisfy the request itself. -/
  | lacksInformation
  /-- The NRF can tell, from the request and from what it has stored, to which NRF the request has to go on. -/
  | nextHopFound
  /-- The intermediate NRF sends the NRF that asked it to the next one, in place of forwarding the request. -/
  | redirectsToNextHop
  /-- The NRF keeps the result that it receives, for later discovery requests. -/
  | cachesForLater
  /-- The NF instance has just registered. -/
  | newlyRegistered
  /-- The NF instance was removed from the NRF. -/
  | deregistered
  /-- An attribute that the subscription monitors, other than an authorization attribute, changed in the profile. -/
  | profileChanged
  /-- The status of the NF instance changed. -/
  | statusChanged
  /-- By a change of its profile, the NF instance begins to match the condition of the subscription, or to be accessible to the subscriber. -/
  | startsMatching
  /-- By a change of its profile, the NF instance no longer matches the condition of the subscription, or is no longer accessible to the subscriber. -/
  | stopsMatching
  /-- Nothing changed in the profile but authorization attributes. -/
  | onlyAuthorizationChanged
  /-- The status with which the NF instance registers, or to which it changes, is CANARY_RELEASE. -/
  | becomesCanary
  /-- The status of a service instance changes to CANARY_RELEASE. -/
  | serviceBecomesCanary
  /-- The subscriber supports the feature "Canary-Release". -/
  | subscriberSupportsCanary
  /-- The entity explicitly asked for complete profiles, and the NRF authorized this. -/
  | completeProfileGranted
  /-- The subscription came through the NRF of the serving PLMN or through an intermediate NRF. -/
  | subscribedThroughAnotherNrf
  /-- The validity time of the subscription is over. -/
  | subscriptionExpired
  /-- The authorization attributes of the NF instance allow the consumer to have access to it. -/
  | accessAuthorized
  /-- The subscription is in another NRF of the same PLMN than the one that receives the request. -/
  | subscriptionHeldElsewhere
  /-- The consumer had discovered the service instance that the change concerns. -/
  | serviceDiscovered
  /-- The change adds a new service instance. -/
  | serviceAdded
  /-- The one that uses the operation is an NRF of another PLMN. -/
  | invokedByNrfOfOtherNetwork
  /-- Both sides support the feature that the operation needs: "Shared-Data-Registration" for the registration, the update and the removal of shared data, "Shared-Data-Retrieval" for their retrieval and for subscriptions to their changes, "SCPDRI" for SCP domain routing information. -/
  | featureSupported
  /-- The shared data are configured by operation and maintenance in an NRF of a higher level. -/
  | sharedDataAtHigherNrf
  /-- The profiles that the consumer discovered or retrieved have one identity of shared data that it does not know. -/
  | oneUnknownSharedDataId
  /-- The profiles that the consumer discovered or retrieved have several identities of shared data that it does not know. -/
  | severalUnknownSharedDataIds
  /-- The NRF needs shared data that it does not have. -/
  | unknownSharedDataNeeded
  /-- The PLMN ID is one of those with which the PLMN of the NRF is configured in it. -/
  | ownPlmnId
  /-- The NRF instance in which the NF registered is down. -/
  | registeredInstanceDown
  /-- The NF is registered in the NRF. -/
  | registered
  /-- The NF instance has the status REGISTERED or CANARY_RELEASE. -/
  | operativeStatus
  /-- The NF got the attribute `nrfFeatures` in the answer to a bootstrapping request. -/
  | nrfFeaturesReceived
  /-- A UUID in the request is written with hexadecimal letters in upper case. -/
  | upperCaseUuid
  /-- The identity is already that of another instance, or of other shared data, in the PLMN of the NRF. -/
  | usedByAnother
  /-- The registration was refused with SHARED_DATA_ID_UNKNOWN. -/
  | refusedForUnknownSharedData
  /-- The registration was refused with SHARED_DATA_NOT_CONFIGURED. -/
  | refusedForMissingConfiguration
  /-- Another consumer already conveys this change of the shared data to the NRF. -/
  | otherConsumerConveysIt
  /-- The heart-beat interval that the NRF gave has passed since the NF last contacted the NRF. -/
  | intervalElapsed
  /-- The NF has not updated its profile for the time that is configured in the NRF for this, which is longer than the heart-beat interval. -/
  | silentTooLong
  /-- The NRF gave the new heart-beat interval to the NF, in the answer to a heart-beat. -/
  | newIntervalTold
  /-- The status of the NF instance is SUSPENDED. -/
  | suspended
  /-- The load changed by less than what is configured to be worth telling. -/
  | minorLoadChange
  /-- The subscription is for a set of NF instances. -/
  | forASet
  /-- The authorization attributes of a part of the NF instances of the set allow the subscription. -/
  | someAuthorized
  /-- The authorization attributes of the NF instances of the subscription allow it for none of them. -/
  | noneAuthorized
  /-- The request asks for the complete profiles of the NF instances. -/
  | completeProfileAsked
  /-- By local policy or by its access token, the entity is allowed to have the complete profiles. -/
  | completeProfileAuthorized
  /-- The consumer still wants the notifications. -/
  | wantsToGoOn
  /-- The validity time of the subscription is about to end. -/
  | aboutToExpire
  /-- The query parameters are the same as those of an earlier search. -/
  | sameQuery
  /-- The query parameters are those of an earlier search with more besides. -/
  | extendsQuery
  /-- The validity period of the earlier result has not ended. -/
  | resultValid
  /-- The policy of the operator allows it. -/
  | policyAllows
  /-- The new query has criteria that the earlier one did not have. -/
  | extraCriteria
  /-- The SCP has complete profiles that the NRF gave it. -/
  | completeProfilesCached
  /-- By the authorization attributes of the complete profile, the NF that sends the service request may have access to the service. -/
  | requesterAuthorized
  /-- A discovery request with the same query parameters is waiting for its answer. -/
  | sameRequestPending
  /-- The NRF supports the parameter. -/
  | parameterSupported
  /-- The attribute `canaryPrecedenceOverPreferred` of the producer in Canary Release condition is true. -/
  | canaryPrecedence
  /-- The entry of the map has another value of `serviceScenarioInd` than the entry that matches the query, which has this attribute. -/
  | otherScenario
  /-- The query has a routing indicator, a SUPI or a DNN that belongs to a partner PLMN: by the configuration of the NRF for an AUSF or UDM, by the operator identifier of the DNN for an SMF. -/
  | rangeOfPartner
  /-- The data have nothing directly to do with the discovery request. -/
  | oftenNotNeeded
  /-- The TLS protection between the NRF and the SEPP of its PLMN relies on telescopic FQDNs. -/
  | telescopicFqdnUsed
  /-- The TLS protection between the NRF and the SEPP of its PLMN relies on the header 3gpp-Sbi-Target-apiRoot. -/
  | targetApiRootUsed
  /-- The communication between the NRF and the SEPP goes through an SCP. -/
  | scpBeforeSepp
  /-- The indirect communication information of the discovery result has `allNfTypesInd` set to true. -/
  | infoForAllTypes
  /-- SCPs of the network are registered in other NRFs too. -/
  | scpsInSeveralNrfs
  /-- The NRF gives SCP domain routing information for the whole network. -/
  | forTheWholeNetwork
  /-- The SCP domain routing information to which the consumer subscribed changed, as when an SCP registered, changed its profile or deregistered. -/
  | routingInfoChanged
  /-- The PLMN uses protection at the transport layer. -/
  | transportProtection
  /-- What the token request says of the consumer matches its public key certificate. -/
  | certificateMatches
  /-- The NRF compared the token request with the public key certificate of the consumer. -/
  | certificateChecked
  /-- The NRF needs services of an NRF of another PLMN. -/
  | servicesOfOtherPlmnNeeded
  /-- The versions of the services of the other NRF are configured. -/
  | versionConfigured
  /-- By the policy of the operator, the service instance does not stay operative while its software is upgraded. -/
  | notKeptOperative
  /-- The service instance still has sessions. -/
  | sessionsRemain
  /-- The instance changed its status to UNDISCOVERABLE before the upgrade. -/
  | madeUndiscoverable
  /-- The producer matches the criteria of the discovery request, its preferences left aside. -/
  | matchesQuery
  /-- The selection conditions of the producer hold for the traffic concerned. -/
  | conditionsMatch
  /-- The producer has the status REGISTERED and `canaryRelease` set to true. -/
  | canaryFlag
  /-- The producer has the status CANARY_RELEASE. -/
  | canaryStatus
  /-- The consumer supports the feature "Canary-Release". -/
  | consumerSupportsCanary
  /-- The attribute `exclusiveCanaryReleaseSelection` is present and true. -/
  | exclusiveCanary
  /-- Among the candidates is a producer in Canary Release condition whose selection conditions match. -/
  | matchingCanaryAvailable
  /-- Attributes of the profile say something else than the selection conditions. -/
  | attributesDisagree
  /-- The communication is indirect, and the SCP selects the producer. -/
  | scpSelects
  /-- The selection conditions concern the UE, whose identities the SCP does not have. -/
  | ueNeededForConditions
  /-- The access to the API is authorized statically, by configuration, without tokens. -/
  | staticAuthorization
  /-- OAuth 2.0 authorization is used on the API that the node is about to use. -/
  | oauthUsed
  /-- The NRF supports registering itself into another NRF. -/
  | registersInOtherNrf
  /-- The NRF to which the service instance belongs supports the feature concerned. -/
  | ownNrfSupportsFeature
  /-- The access token is asked for producers of an NF type (true), or for one given NF instance or NF service instance (false). -/
  | tokenForNfType
  /-- The token is asked for an hSMF in home routed roaming, and the NSSF of the home PLMN gave the URI of the token service of the home NRF. -/
  | homeRoutedHsmf
  /-- The token is asked by a DCCF that collects data from producers on behalf of a source NF. -/
  | dccfForSource
  /-- The token is asked by an NWDAF with MTLF that requests ML models on behalf of another ML model consumer. -/
  | mtlfForMlConsumer
  /-- The token is asked by an NWDAF with MTLF or AnLF, or both, for services of MTLF or AnLF; at the producer, the producer is such an NWDAF. -/
  | forMlServices
  /-- The consumer is an NWDAF with MTLF that asks for a token for MTLF services and supports interoperability. -/
  | mtlfInteroperable
  /-- The token is asked by an NWDAF, an internal AF or a NEF on behalf of an external AF, acting as VFL server, for VFL services towards VFL clients. -/
  | vflServer
  /-- The token is asked by an NWDAF acting as VFL server for access to an external AF as VFL client, or by a NEF for an external AF that performs VFL services. -/
  | vflTowardsExternalAf
  /-- The request goes to a target core network by subscription-based routing. -/
  | subscriptionBasedRouting
  /-- The authorization parameters in the profile of the target NF, such as allowedNfTypes, allow the requester to have access to it. -/
  | requesterAllowedByProfile
  /-- The producer does not understand the claim of the token that the decision is about. -/
  | claimNotUnderstood
  /-- The NRF supports roaming and interconnection, where consumer and producer belong to different PLMNs or SNPNs. -/
  | supportsRoaming
  /-- The NRF supports pagination, it answered before the same query parameters, and the ETag of the collection of NF instances has not changed since. -/
  | samePageAsked
  /-- NF instances were added to the NRF, or removed from it, since the entity tag given before for the list. -/
  | listChanged
  /-- During successive requests for pages of the list of NF instances, the consumer receives an entity tag that differs from the one before. -/
  | otherListTagReceived
  /-- The consumer asks for the URIs of the NF instances page by page, a subset at a time. -/
  | pagedRetrieval
  /-- The redirection is permanent (true) or temporary (false). -/
  | permanentRedirection
  /-- The bootstrapping information received has no status of the NRF. -/
  | bootstrapStatusAbsent
  /-- The bootstrapping information received has no `nrfFeatures`. -/
  | nrfFeaturesAbsent
deriving DecidableEq

/-! ## Decisions -/

/-- What a node does, or does not. `about` stands for the text that comes with the choice, as each says.
From: 29.510 5, 29.510 6.1, 29.510 6.3, 29.510 6.4, 29.510 D -/
inductive NrfChoice where
  /-- An intermediate NRF gives a request on to the next NRF, by forwarding it or by redirecting the NRF that sent it. `about`: the kind of request, "subscription", "discovery" or "token". -/
  | handsOver
  /-- An NRF sends the request that it received on to another NRF that is configured in it. `about`: as in `handsOver`. -/
  | asksAnotherNrf
  /-- An intermediate NRF has the information with which it finds the next one. `about`: from where, "configuration" or "registration of the NRF". -/
  | learnsNextHop
  /-- The NRF of the serving PLMN keeps a state for a subscription created in another PLMN. -/
  | keepsState
  /-- An NRF puts information on the NRF that holds a subscription into the identity of this subscription. -/
  | putsRoutingInTheIdentity
  /-- The NRF notifies a subscriber of an event of an NF instance. -/
  | notifies
  /-- An NRF forwards the update or the removal of a subscription to the NRF that holds the subscription. `about`: "update" or "removal". -/
  | forwardsToTheHolder
  /-- A consumer applies a change of a profile, received in a notification, to the profile that it has. `about`: what changed, "service instance" or "other attribute". -/
  | appliesChange
  /-- A node retrieves shared data from an NRF. `about`: "SharedDataRetrieval" for one, "SharedDataListRetrieval" for a list, or "either" when it does not matter. -/
  | readsSharedData
  /-- An NRF offers one of its services. `about`: its name. -/
  | offersService
  /-- The procedures that are defined for NF instances of two PLMNs are used, and not those for one PLMN. `about`: the scenario. -/
  | usesProcedures
  /-- An NRF registers, updates and deregisters the profiles of the NF instances of a PLMN ID. -/
  | servesPlmnId
  /-- An NRF instance of an NRF set shares its data with the other instances of the set. `about`: "NF profiles" or "subscriptions". -/
  | sharesContext
  /-- A consumer learns the identity of the NRF set. `about`: from "configuration" or from the "bootstrapping response". -/
  | learnsTheSet
  /-- A consumer registers with an NRF instance of the set. `about`: which, such as "any instance". -/
  | registersWith
  /-- A consumer registers again with another NRF instance of the same set. -/
  | registersAgain
  /-- An NRF gives a binding indication to a consumer, for the instance of the NRF set that it prefers. `about`: with the answer to which request, "registration", "update" or "heart-beat". -/
  | givesBinding
  /-- An NRF lets other NFs discover an NF instance. -/
  | makesDiscoverable
  /-- An NRF accepts the NF type of an instance that registers. `about`: "defined type" for one of the enumeration NFType, "custom type" for any other. -/
  | acceptsNfType
  /-- An NRF accepts an attribute of a profile and stores it with the profile. `about`: "customInfo", "vendor-specific attribute", or "attribute of unknown type". -/
  | storesAttribute
  /-- An NRF accepts the change of an attribute of a profile that is registered. `about`: as in `storesAttribute`. -/
  | changesAttribute
  /-- An NF asks the NRF for its capabilities, with an OPTIONS request, before it registers. -/
  | checksCapabilities
  /-- An NRF tells one of its capabilities in the answer to an OPTIONS request. `about`: "compressed content" for registrations, or "attributes of the profile". -/
  | tellsCapability
  /-- A consumer registers a resource with an identity that it chose. `about`: "NF instance" or "shared data". -/
  | usesIdentity
  /-- An NRF handles a request as if its UUIDs were written in lower case. -/
  | treatsAsLowerCase
  /-- An NF registers the shared data that the NRF does not know, then registers its profile again. -/
  | registersSharedDataFirst
  /-- An NF registers its profile again, without identities of shared data. -/
  | registersWithoutSharedData
  /-- An NRF uses the profile of an NRF that registered in it to choose where to forward or to redirect discovery requests. -/
  | usesInformationOfNrf
  /-- An NRF applies the operations of a patch, to a profile or to shared data. `about`: "all" of them, or "a part" of them. -/
  | appliesPatch
  /-- An NRF removes what is deregistered. `about`: "profile" or "shared data". -/
  | removes
  /-- An NRF supports the registration, the update or the removal of shared data by the NFs. `about`: the operation. -/
  | supportsSharedDataOperation
  /-- Operation and maintenance makes a change of shared data at the consumers that share them. `about`: "all of them" or "a part of them". -/
  | changesSharedDataAt
  /-- Operation and maintenance lets a consumer convey a change of shared data to the NRF. `about`: "replacement" or "partial update". -/
  | letsConvey
  /-- A registered NF contacts the NRF with a heart-beat. -/
  | sendsHeartBeat
  /-- An NRF changes the status of an NF instance to SUSPENDED for want of heart-beats. -/
  | suspends
  /-- An NRF checks the heart-beats of an NF with the new interval, in place of the one that it gave before. -/
  | checksWithNewInterval
  /-- An NF does not tell a change of its load in its heart-beat. -/
  | withholdsLoad
  /-- An NRF checks the attributes of the requester in a subscription, and its access token if there is one, against the authorization attributes of the NF instances. -/
  | checksAuthorization
  /-- An NRF accepts a subscription. -/
  | acceptsSubscription
  /-- An NRF verifies whether the entity is allowed to have complete profiles. `about`: "subscription" or "discovery". -/
  | verifiesCompleteProfile
  /-- An NRF gives complete profiles, with their authorization attributes. `about`: as in `verifiesCompleteProfile`. -/
  | givesCompleteProfile
  /-- A consumer is ready to receive notifications at the callback URI of its subscription. -/
  | isReadyAtCallback
  /-- A consumer creates a new subscription after the end of one. `about`: "NF instances" or "SCP domain routing information". -/
  | subscribesAgain
  /-- A consumer asks the NRF for a new validity time of its subscription. -/
  | prolongs
  /-- A consumer considers, before a discovery request, whether the result of an earlier one can serve. -/
  | considersReuse
  /-- A consumer uses the result of an earlier discovery in place of a new request. -/
  | reusesResult
  /-- A consumer filters a result that it reuses with the criteria that the earlier query did not have. -/
  | filtersItself
  /-- An SCP uses the complete profiles that it cached for service requests of NFs with other requester's information. -/
  | servesOtherRequesters
  /-- An SCP checks, in the complete profiles that it cached, that the NF that sends a service request may have access to the service. -/
  | checksCachedAuthorization
  /-- A consumer sends a discovery request to the NRF. -/
  | sendsDiscovery
  /-- An NRF takes a parameter of a request into account. `about`: "discovery" or "token request". -/
  | usesParameter
  /-- An NRF goes on with the other parameters of a request when one is not supported. `about`: as in `usesParameter`. -/
  | processesTheRest
  /-- A consumer uses the indication of ignored query parameters to judge whether the NF instances found can all be used. -/
  | judgesTheResult
  /-- An NRF gives, in the profile of a BSF, an entry of the map of `BsfInfo` objects. -/
  | givesBsfEntry
  /-- An NRF supports the routing by subscription to a target core network. `about`: the NF type to discover, "AUSF", "UDM" or "SMF". -/
  | supportsPartnerRouting
  /-- An NRF is configured with what the AUSFs and UDMs of a partner PLMN serve. `about`: "routing indicators" or "SUPI ranges". -/
  | hasPartnerConfiguration
  /-- An NRF asks an NRF of the target PLMN for the discovery. `about`: as in `supportsPartnerRouting`. -/
  | asksPartnerNrf
  /-- The NRF of the home PLMN leaves data out of the profiles for the NRF of another PLMN. -/
  | simplifiesResult
  /-- The NRF of the serving PLMN is configured with a name for the access to an NRF of another PLMN. `about`: "telescopic FQDN of the home NRF", "FQDN of the SEPP" or "FQDN of the SCP". -/
  | isConfiguredWith
  /-- An NRF finds out what a consumer did not say of the target. `about`: "identity of the target PLMN" or "URI of the discovery service there". -/
  | resolvesTarget
  /-- What a discovery result asks for on the selection in the target domain is applied to an NF type. `about`: "requested NF type" or "other NF type". -/
  | appliesSelectionInfo
  /-- An NRF gets the local SCP domain routing information of the other NRFs, and joins it with its own. -/
  | joinsLocalRouting
  /-- An NRF notifies a consumer, which subscribed to it, of a change of SCP domain routing information. `about`: "routing information of the network" or "local routing information". -/
  | notifiesRouting
  /-- A consumer and the NRF authenticate each other for a token request. `about`: by "TLS", or by "NDS or physical security". -/
  | authenticatesBy
  /-- An NRF compares what a token request says of the consumer with its public key certificate. `about`: the request, "token request", "subscription" or "discovery". -/
  | comparesCertificate
  /-- An NRF makes the other checks of the authorization of a token request. -/
  | makesOtherChecks
  /-- An NRF offers the endpoint where the key of a token issuer can be asked for. -/
  | offersKeyRetrieval
  /-- A node uses the bootstrapping service of an NRF. `about`: "another PLMN" or "the same PLMN". -/
  | bootstraps
  /-- A service instance changes its status before the upgrade of its software. `about`: the new status, "UNDISCOVERABLE" or "SUSPENDED". -/
  | changesStatus
  /-- An NRF puts a producer in Canary Release condition before those that match the preferences of the discovery request. -/
  | prefersCanaries
  /-- An NRF puts the producers that match the preferences of the discovery request before the others, once the producers in Canary Release condition that have precedence are placed. -/
  | ordersRest
  /-- An NRF adds, after those that match the preferences, producers that do not match them. -/
  | addsLastChoices
  /-- An operator deploys, in one NF instance, distinct service instances with the former and with the new software, the latter in Canary Release condition. -/
  | deploysServices
  /-- An operator sets `canaryPrecedenceOverPreferred` to true for a producer in Canary Release condition. -/
  | setsPrecedence
  /-- The one that selects evaluates the selection conditions of a producer in Canary Release condition. `about`: "NF", "SCP" or "SEPP", what the producer is. -/
  | evaluatesConditions
  /-- The one that selects takes a producer in Canary Release condition. `about`: as in `evaluatesConditions`. -/
  | selectsCanary
  /-- The one that selects takes a producer that is not in Canary Release condition. -/
  | selectsOther
  /-- The one that selects lets the selection conditions decide where they disagree with attributes of the profile. -/
  | followsConditions
  /-- The one that selects takes the attributes of the discovered profiles into account. -/
  | weighsProfile
  /-- An SCP selects the producer for a consumer. -/
  | selectsForConsumer
  /-- A consumer gives the SCP the information on the UE that the selection conditions need. `about`: in "3gpp-Sbi-Correlation-Info" or in "discovery headers"; "any way" when it does not matter. -/
  | givesUeInformation
  /-- A consumer looks at `canaryRelease` in the profile of a producer. -/
  | looksAtCanaryFlag
  /-- A node follows the clause, of 29.500, of IETF RFC 6749 or of 29.510 annex A, to which the API refers for this matter. `about`: the clause, as `commonClauses` writes it. -/
  | appliesClause
  /-- A node supports gzip coding. `about`: "requests", "responses", "notifications received", or "indication in Accept-Encoding" for an NRF that says it supports it. -/
  | supportsGzip
  /-- A node supports a content type of an NRF API. `about`: the name of the API, a space and the media type, such as "nnrf-nfm application/json". -/
  | supportsContentType
  /-- The NRF authorizes the access to its NFManagement API by OAuth 2.0 with the Client Credentials grant, as authorization server. -/
  | authorizesWithOAuth
  /-- A consumer obtains a token with the Access Token Request service of the authorization server before it uses the API. -/
  | obtainsTokenFirst
  /-- A node supports a feature of an NRF API. `about`: the name of the API, a space and the name of the feature, such as "nnrf-nfm Service-Map". -/
  | supportsFeature
  /-- A consumer concludes that the list of NF instances in the NRF has changed. -/
  | concludesListChanged
  /-- A consumer starts the paged retrieval of the list of NF instances again. -/
  | restartsPaging
  /-- A consumer sends the token request directly to the target PLMN, without passing through another PLMN such as the HPLMN. -/
  | routesTokenRequestDirectly
  /-- A producer ignores a claim of an access token that it received. `about`: the name of the claim. -/
  | ignoresClaim
  /-- An NRF supports giving a claim in the access tokens that it issues. `about`: the name of the claim. -/
  | providesClaim
  /-- The NRF supports an endpoint of its AccessToken service. `about`: "token" or "retrieve-key". -/
  | supportsEndpoint
  /-- A consumer considers that the NRF that answered a bootstrapping request is operative. -/
  | considersOperative
  /-- A consumer concludes that the NRF supports no feature. -/
  | concludesNoFeature
deriving DecidableEq

/-! ## Acts -/

/-- What a node does or knows, beside what `SbiAct` says.
* `chooses exchange choice about circumstances b`: it does this, or it does not, in these circumstances. `exchange` is the message that gives the occasion, `0` if there is none: what the node knows of it counts too. It changes nothing in what is remembered.
* `invokes op about circumstances b`: it uses this operation, or the NRF does towards it, for instances of this kind, or renounces it. `about`: `"NF"`, `"SCP"`, `"SEPP"`, `"NRF"` or `"shared data"`. It changes nothing either.
* `knows exchange circumstances`: what it knows of the exchange, told before the message that it sends in it. What is said of a circumstance replaces what was said before of the same one; the others stay.
* `intends exchange op`: the client means this operation by the request with this number, whatever its form is. It is told before the request, and stays for the response.
* `goesOnFrom exchange before`: the request with this number is a consequence of this earlier exchange, whose Location header it follows: the one that created the subscription, or the one that was redirected. It is told before the request.
From: none, it gathers what 29.510 says can happen to a node -/
inductive NrfAct where
  | chooses (exchange : Nat) (choice : NrfChoice) (about : String) (circumstances : List (NrfCondition × Bool)) (b : Bool)
  | invokes (op : NrfOp) (about : String) (circumstances : List (NrfCondition × Bool)) (b : Bool)
  | knows (exchange : Nat) (circumstances : List (NrfCondition × Bool))
  | intends (exchange : Nat) (op : NrfOp)
  | goesOnFrom (exchange before : Nat)
deriving DecidableEq

/-! ## As lines of a capture -/

def NrfOp.all : List NrfOp := [
  .putProfile, .updateProfile, .heartBeat, .deregister, .putSharedData, .updateSharedData, .deregisterSharedData, .subscribe, .updateSubscription, .unsubscribe, .notifyStatus, .listInstances, .checkCapabilities, .retrieveProfile,
  .retrieveSharedData, .retrieveSharedDataList, .discover, .getRoutingInfo, .subscribeRoutingInfo, .notifyRoutingInfo, .unsubscribeRoutingInfo, .getToken, .retrieveKey, .bootstrap]
instance : Packs NrfOp := packsIn NrfOp.all .discover
def NrfCondition.all : List NrfCondition := [
  .targetInOtherNetwork, .targetNetworkUnknown, .nothingModified, .nrfInSet, .instancesFoundInMap, .sentToTheHoldingNrf, .localRouting, .selectionAtTargetSupported, .customNfType, .sharedRegistrationSupported, .canaryCondition,
  .alreadyRegistered, .succeeded, .encodingError, .unknownSharedDataIds, .sharedDataConfiguredLocally, .internalError, .resourceUnknown, .writeAccessRefused, .accessRefused, .entityTagOutdated, .otherConflict, .identityMismatch,
  .requestFails, .nextHopUnknown, .callbackUnknown, .redirects, .nothingMatches, .noScpDomain, .typeSpecificDataStored, .ignoredIndicationSupported, .selectionHerePreferred, .informationMissing, .tokenRequiredByHome,
  .expiryKnownOtherwise, .lacksInformation, .nextHopFound, .redirectsToNextHop, .cachesForLater, .newlyRegistered, .deregistered, .profileChanged, .statusChanged, .startsMatching, .stopsMatching, .onlyAuthorizationChanged,
  .becomesCanary, .serviceBecomesCanary, .subscriberSupportsCanary, .completeProfileGranted, .subscribedThroughAnotherNrf, .subscriptionExpired, .accessAuthorized, .subscriptionHeldElsewhere, .serviceDiscovered, .serviceAdded,
  .invokedByNrfOfOtherNetwork, .featureSupported, .sharedDataAtHigherNrf, .oneUnknownSharedDataId, .severalUnknownSharedDataIds, .unknownSharedDataNeeded, .ownPlmnId, .registeredInstanceDown, .registered, .operativeStatus,
  .nrfFeaturesReceived, .upperCaseUuid, .usedByAnother, .refusedForUnknownSharedData, .refusedForMissingConfiguration, .otherConsumerConveysIt, .intervalElapsed, .silentTooLong, .newIntervalTold, .suspended, .minorLoadChange,
  .forASet, .someAuthorized, .noneAuthorized, .completeProfileAsked, .completeProfileAuthorized, .wantsToGoOn, .aboutToExpire, .sameQuery, .extendsQuery, .resultValid, .policyAllows, .extraCriteria, .completeProfilesCached,
  .requesterAuthorized, .sameRequestPending, .parameterSupported, .canaryPrecedence, .otherScenario, .rangeOfPartner, .oftenNotNeeded, .telescopicFqdnUsed, .targetApiRootUsed, .scpBeforeSepp, .infoForAllTypes, .scpsInSeveralNrfs,
  .forTheWholeNetwork, .routingInfoChanged, .transportProtection, .certificateMatches, .certificateChecked, .servicesOfOtherPlmnNeeded, .versionConfigured, .notKeptOperative, .sessionsRemain, .madeUndiscoverable, .matchesQuery,
  .conditionsMatch, .canaryFlag, .canaryStatus, .consumerSupportsCanary, .exclusiveCanary, .matchingCanaryAvailable, .attributesDisagree, .scpSelects, .ueNeededForConditions,
  .staticAuthorization, .oauthUsed, .registersInOtherNrf, .ownNrfSupportsFeature, .tokenForNfType, .homeRoutedHsmf, .dccfForSource, .mtlfForMlConsumer, .forMlServices, .mtlfInteroperable, .vflServer, .vflTowardsExternalAf, .subscriptionBasedRouting, .requesterAllowedByProfile, .claimNotUnderstood, .supportsRoaming, .samePageAsked, .listChanged, .otherListTagReceived, .pagedRetrieval, .permanentRedirection, .bootstrapStatusAbsent, .nrfFeaturesAbsent]
instance : Packs NrfCondition := packsIn NrfCondition.all .succeeded
def NrfChoice.all : List NrfChoice := [
  .handsOver, .asksAnotherNrf, .learnsNextHop, .keepsState, .putsRoutingInTheIdentity, .notifies, .forwardsToTheHolder, .appliesChange, .readsSharedData, .offersService, .usesProcedures, .servesPlmnId, .sharesContext,
  .learnsTheSet, .registersWith, .registersAgain, .givesBinding, .makesDiscoverable, .acceptsNfType, .storesAttribute, .changesAttribute, .checksCapabilities, .tellsCapability, .usesIdentity, .treatsAsLowerCase,
  .registersSharedDataFirst, .registersWithoutSharedData, .usesInformationOfNrf, .appliesPatch, .removes, .supportsSharedDataOperation, .changesSharedDataAt, .letsConvey, .sendsHeartBeat, .suspends, .checksWithNewInterval,
  .withholdsLoad, .checksAuthorization, .acceptsSubscription, .verifiesCompleteProfile, .givesCompleteProfile, .isReadyAtCallback, .subscribesAgain, .prolongs, .considersReuse, .reusesResult, .filtersItself,
  .servesOtherRequesters, .checksCachedAuthorization, .sendsDiscovery, .usesParameter, .processesTheRest, .judgesTheResult, .givesBsfEntry, .supportsPartnerRouting, .hasPartnerConfiguration, .asksPartnerNrf, .simplifiesResult,
  .isConfiguredWith, .resolvesTarget, .appliesSelectionInfo, .joinsLocalRouting, .notifiesRouting, .authenticatesBy, .comparesCertificate, .makesOtherChecks, .offersKeyRetrieval, .bootstraps, .changesStatus, .prefersCanaries,
  .ordersRest, .addsLastChoices, .deploysServices, .setsPrecedence, .evaluatesConditions, .selectsCanary, .selectsOther, .followsConditions, .weighsProfile, .selectsForConsumer, .givesUeInformation, .looksAtCanaryFlag,
  .appliesClause, .supportsGzip, .supportsContentType, .authorizesWithOAuth, .obtainsTokenFirst, .supportsFeature, .concludesListChanged, .restartsPaging, .routesTokenRequestDirectly, .ignoresClaim, .providesClaim, .supportsEndpoint, .considersOperative, .concludesNoFeature]
instance : Packs NrfChoice := packsIn NrfChoice.all .notifies

def NrfAct.words : NrfAct → String
  | .chooses .. => "NRF chooses"
  | .invokes .. => "NRF invokes"
  | .knows .. => "NRF knows"
  | .intends .. => "NRF intends"
  | .goesOnFrom .. => "NRF goes on from"
def NrfAct.data : NrfAct → Octets
  | .chooses e c a l b => join [pack e, pack c, pack a, pack l, pack b]
  | .invokes o a l b => join [pack o, pack a, pack l, pack b]
  | .knows e l => join [pack e, pack l]
  | .intends e o => join [pack e, pack o]
  | .goesOnFrom e f => join [pack e, pack f]
def NrfAct.ofWords (words : String) (o : Octets) : Option NrfAct :=
  let l := partsOf o
  match words with
  | "NRF chooses" => some (.chooses (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
  | "NRF invokes" => some (.invokes (part l 0) (part l 1) (part l 2) (part l 3))
  | "NRF knows" => some (.knows (part l 0) (part l 1))
  | "NRF intends" => some (.intends (part l 0) (part l 1))
  | "NRF goes on from" => some (.goesOnFrom (part l 0) (part l 1))
  | _ => none
instance : Said NrfAct := ⟨NrfAct.words, NrfAct.data, NrfAct.ofWords⟩

/-! What is said is read back as it was said. -/

example : ∀ a ∈ ([.invokes .getToken "NF" [(.succeeded, false)] true, .knows 7 [(.succeeded, true), (.internalError, false)], .intends 8 .bootstrap, .goesOnFrom 9 8] : List NrfAct), NrfAct.ofWords a.words a.data = some a := by decide +kernel
example : ∀ c ∈ NrfChoice.all, NrfAct.ofWords "NRF chooses" (NrfAct.chooses 7 c "a" [(.succeeded, false)] true).data = some (.chooses 7 c "a" [(.succeeded, false)] true) := by decide +kernel
example : ∀ c ∈ NrfCondition.all, NrfAct.ofWords "NRF knows" (NrfAct.knows 7 [(c, true)]).data = some (.knows 7 [(c, true)]) := by decide +kernel
example : ∀ o ∈ NrfOp.all, NrfAct.ofWords "NRF intends" (NrfAct.intends 7 o).data = some (.intends 7 o) := by decide +kernel

end FiveG.Nrf
