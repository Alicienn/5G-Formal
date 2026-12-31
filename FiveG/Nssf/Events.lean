import FiveG.Sbi.Events

/-! What can happen at an NSSF and around it, beside the messages and acts of `FiveG/Sbi/Events.lean`: the circumstances that a node knows, the decisions that it takes, and the operations that it uses (29.531).

A course of events about the NSSF is one of the service based interfaces: nodes are told with `SbiAct.configured`, an NSSF with the NF type "NSSF", an SCP and a SEPP with their kind, an SMF combined with a PGW-C with the NF type "SMF"; requests and responses are messages of `FiveG/Sbi/Events.lean`, with their facts. The acts below are added to them, in lines `inside` whose words begin with `NSSF`; the rules on HTTP do not see them.

A notification is a request with the fact `callback "Nnssf_NSSAIAvailability_Notification" 1`. What is said between nodes in the facts `known thing value` has these things, beside those of `FiveG/Sbi/Events.lean`. What is not said is not judged.
* An S-NSSAI is written as the key of a map: `"1"`, or `"1-0000ab"` with its slice differentiator.
* What the consumer knows of the UE: `"PLMN of the SUPI"`, written `"999-01"`; `"TAC of the UE"`; `"subscribed S-NSSAI"`, each one; `"default subscribed S-NSSAI"`, each one that is marked as default; `"NSSRG of a subscribed S-NSSAI"`, written `"1-0000ab in group"`; `"S-NSSAI allowed over the current access"`, `"S-NSSAI allowed over the other access"`, `"S-NSSAI to map"`, `"S-NSSAI requested by the UE"`, or taken from the source side in a handover, in the form that the serving PLMN uses, `"S-NSSAI rejected in the registration area"`, each one; `"current access type"`, `"other access type"`; `"S-NSSAI of the PDU session"`, in the serving PLMN, and `"home S-NSSAI of the PDU session"`.
* What the NSSF decided: `"S-NSSAI allowed over 3GPP_ACCESS"`, `"S-NSSAI allowed over NON_3GPP_ACCESS"`, `"configured S-NSSAI"`, `"S-NSSAI rejected in the PLMN"`, `"S-NSSAI rejected in the TA"`, `"target S-NSSAI"`, `"candidate AMF"`, each one; `"target AMF set"`, `"target AMF service set"`; `"NRF service that requires OAuth 2.0"`, `"NRF service that does not require OAuth 2.0"`; `"accepted event"`, each one.
* `"slice mapping"`, known by either side: each S-NSSAI of the serving network with the one of the home network, written `"1-0000ab = 2-0000cd"`. `"NSAG association"`: each NSAG with an S-NSSAI, written `"3 = 1-0000ab"`.
* `"S-NSSAI supported in a TA"`, known by the consumer, and `"S-NSSAI authorized in a TA"`, known by the NSSF: written `"0000a1 = 1-0000ab"`, with the TAC first. `"TAC without authorized S-NSSAI"`, each one.
* `"S-NSSAI restricted in a TA"`, known by the NSSF: written `"0000a1 = 1-0000ab for 999-01"`, with the PLMN for which it is restricted, or `"0000a1 = 1-0000ab for all"`.
* `"AMF set of the consumer"`; `"TAC that the consumer supports"`, each one; `"event wanted"`, each event type to which the consumer wants to subscribe; `"S-NSSAI to watch for replacement"`, `"S-NSSAI to watch for validity time"`, `"S-NSSAI of a slice instance to watch"`, `"NSI to watch"`, each one; `"PLMN of the S-NSSAI to watch"`; `"event added to the subscription"`, each one that a modification added after the creation.
* For a notification: `"NSI whose status changed"`, `"S-NSSAI whose status changed"`, `"S-NSSAI whose validity time changed"`, each one, and `"callback URI"`.
* `"feature that the peer lacks"`: the name of each feature of the API that the sender knows not to be supported by the other side; `"feature that the sender lacks"`, that it does not support itself. -/
namespace FiveG.Nssf
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack packsIn join partsOf part Said)
open FiveG.Sbi

/-! ## Operations -/

/-- The operations of the services of the NSSF, one for each kind of request.
From: 29.531 5.2.2.1, 29.531 5.3.2.1 -/
inductive NssfOp where
  /-- Retrieval of network slice information: the GET request of the NSSelection service. -/
  | getSliceInformation
  /-- Creation, or complete replacement, of the NSSAI availability information of an NF. -/
  | putAvailability
  /-- Update of a part of it. -/
  | patchAvailability
  /-- Removal of it. -/
  | deleteAvailability
  /-- Creation of a subscription to events of the NSSF. -/
  | subscribeToEvents
  /-- Modification of such a subscription. -/
  | patchSubscription
  /-- Removal of such a subscription. -/
  | deleteSubscription
  /-- Notification of the NSSF to a subscriber. -/
  | notifyEvents
  /-- OPTIONS request for the communication options of the NSSF. -/
  | askOptions
deriving DecidableEq

/-! ## Circumstances -/

/-- A circumstance that a node knows when it sends a message or takes a decision. It is given with whether it holds; what is not given is not known.
From: 29.531 5, 29.531 6 -/
inductive NssfCondition where
  /-- The information is requested during an initial registration in 5GS. -/
  | duringInitialRegistration
  /-- It is requested during a mobility registration update in 5GS. -/
  | duringMobilityRegistration
  /-- It is requested during a handover from EPS to 5GS that uses the N26 interface. -/
  | duringHandoverFromEps
  /-- It is requested during the mobility registration of an idle UE that comes from EPS, with the N26 interface. -/
  | duringIdleMobilityFromEps
  /-- It is requested during a handover inside 5GS. -/
  | duringHandoverIn5gs
  /-- It is requested during the establishment of a PDU session. -/
  | duringPduSession
  /-- It is requested during a UE configuration update. -/
  | duringConfigurationUpdate
  /-- It is requested during the establishment of a PDN connection in EPC. -/
  | duringPdnConnection
  /-- It is requested for a purpose that has no parameter of its own, such as the slice load analytics of an NWDAF. -/
  | forOtherPurpose
  /-- The UE is served in the case of Indirect Network Sharing: the serving PLMN is the network of the hosting operator, and the subscriber is one of a participating operator. -/
  | indirectSharing
  /-- The request goes to an NSSF of the serving PLMN. -/
  | toServingNssf
  /-- The request goes from the NSSF of the serving PLMN to the one of the home PLMN. -/
  | toHomeNssf
  /-- The UE is roaming: its subscription is one of another PLMN than the serving one. -/
  | roaming
  /-- The PDU session of the roaming UE is a local breakout session. -/
  | localBreakout
  /-- The PDU session of the roaming UE is home routed. -/
  | homeRouted
  /-- The AMF wants the information with which slices and AMF are selected. -/
  | wantsSliceSelection
  /-- The AMF wants the S-NSSAIs of the VPLMN that correspond to S-NSSAIs of the HPLMN. -/
  | wantsSliceMapping
  /-- The old GUTI that the UE gave is a native 5G-GUTI. -/
  | nativeGuti
  /-- The consumer has an Allowed NSSAI of the UE for the access over which it now comes. -/
  | allowedKnownHere
  /-- The consumer has an Allowed NSSAI of the UE for the other access. -/
  | allowedKnownThere
  /-- The UE was registered before with this consumer over the other access. -/
  | registeredThere
  /-- The UE gave the Default Configured NSSAI Indication in its registration. -/
  | defaultConfiguredIndicated
  /-- The UDM indicated to the AMF that the network slice subscription changed. -/
  | subscriptionChanged
  /-- The UE told that it supports restrictions to the slices with which it registers at once (NSSRG). -/
  | ueSupportsNssrg
  /-- The UE told in a 5GMM procedure that it supports groups of slices for the access stratum (NSAG). -/
  | ueSupportsNsag
  /-- The UDM asks that all the subscribed S-NSSAIs are given to UEs that do not tell support of NSSRG. -/
  | allSlicesAsked
  /-- The UE has to be redirected to the frequency bands that are dedicated to an S-NSSAI. -/
  | redirectionNeeded
  /-- The sender supports at least one of the features that the API defines. -/
  | supportsSomeFeature
  /-- What the request asks for was done. -/
  | succeeded
  /-- The Requested NSSAI has an S-NSSAI that is not valid in the serving PLMN. -/
  | requestedNotValid
  /-- No S-NSSAI of the Requested NSSAI is permitted. -/
  | noneRequestedPermitted
  /-- A subscribed S-NSSAI marked as default is available in the current tracking area. -/
  | defaultAvailable
  /-- The NSSF has NSAG information for the UE. -/
  | nsagAvailable
  /-- The PLMN of the NSSF reallocates the AMF through the RAN, with the REROUTE NAS REQUEST of NGAP. -/
  | reallocatesThroughRan
  /-- After the update, no S-NSSAI is authorized in any of the tracking areas of the NF. -/
  | emptyAfterUpdate
  /-- The NSSF finds no slice instance, no mapping and no slice information for what is requested. -/
  | noSliceFound
  /-- The consumer is not authorized to do what it asks for. -/
  | notAuthorized
  /-- The S-NSSAI, or the tracking area, that the consumer gives is not supported in the PLMN. -/
  | snssaiNotSupported
  /-- The consumer is authorized, but there is no availability information under the NF identity of the request. -/
  | availabilityUnknown
  /-- The subscription that the request names is not in the NSSF. -/
  | subscriptionUnknown
  /-- The NSSF supports none of the events of the subscription. -/
  | noEventSupported
  /-- The callback URI exists, but the consumer has no context for the notification. -/
  | contextMissing
  /-- The consumer does not know the callback URI to which the notification was sent. -/
  | callbackUnknown
  /-- The receiver of the request sends its client to another instance. -/
  | redirects
  /-- The new target is another NSSF of the same NSSF set. -/
  | toAnotherOfTheSet
  /-- The S-NSSAIs concerned are S-NSSAIs of the HPLMN. -/
  | homeSnssaiMeant
  /-- The subscription is to apply to all S-NSSAIs. -/
  | forAllSnssais
  /-- The subscription is to apply to all network slice instances. -/
  | forAllNsis
  /-- The subscription is to apply to all the tracking areas of the AMF set. -/
  | forAllTaisOfTheSet
  /-- The consumer knows that the NSSF supports the feature "ONSSAI". -/
  | knowsOnssaiSupport
  /-- By the policy of the operator, and in view of the time that the consumer suggested, the subscription has to have an expiry time. -/
  | expiryNeeded
  /-- The NSSF has authorized availability information for the tracking areas of the subscription. -/
  | authorizedAvailable
  /-- The S-NSSAIs available, or restricted, in a tracking area of the subscription changed. -/
  | availabilityChanged
  /-- The status of a slice instance of the subscription changed: it is congested or no longer available. -/
  | nsiUnavailable
  /-- An S-NSSAI of the subscription becomes unavailable. -/
  | snssaiUnavailable
  /-- An S-NSSAI of the subscription becomes available again. -/
  | snssaiAvailableAgain
  /-- The validity time of an S-NSSAI of the subscription changed. -/
  | validityChanged
  /-- No supported S-NSSAI is authorized in any of the tracking areas of the subscription. -/
  | noneAuthorizedAnywhere
  /-- The subscriber told that it supports the feature "EANAN". -/
  | subscriberSupportsEanan
  /-- The consumer has a subscription to this event, for the S-NSSAI, the slice instance or the tracking area concerned. -/
  | subscribedToIt
  /-- The change comes from an update of the supported S-NSSAIs by this very consumer. -/
  | causedByThisConsumer
  /-- The expiry time of the subscription has passed. -/
  | subscriptionExpired
  /-- The NSSF of the home PLMN notified this event to the one of the serving PLMN. -/
  | homeNssfNotified
  /-- The consumer wants to receive notifications further. -/
  | wantsToGoOn
  /-- The NSSF does not know the target AMF set by other means, such as updates from the AMFs. -/
  | amfSetUnknown
  /-- The feature that `about` names, or on which the operation rests, is supported. -/
  | featureSupported
  /-- The consumer created the subscription itself. -/
  | ownSubscription
  /-- The attribute that `about` names is not in the message received. -/
  | attributeAbsent
  /-- The node has to do, or to know, what the operation or the attribute that `about` names is for. -/
  | needsIt
  /-- The answer of the NSSF says that the NRF requires OAuth 2.0 for the service. -/
  | oauthRequired
  /-- The restriction received has `roamingRestriction` set to true. -/
  | allPlmnsRestricted
  /-- The load information that an NWDAF provides on a slice instance shows that the slice is overloaded. -/
  | overloaded
  /-- The notification received has an empty list of authorized availability data. -/
  | emptyListReceived
  /-- The consumer uses the same callback URI for several subscriptions. -/
  | sharedCallback
  /-- The NSSF has information on how the replacement mitigates a congestion. -/
  | nearCongestion
  /-- OAuth 2.0 is used for the access to the API. -/
  | oauthUsed
deriving DecidableEq

/-! ## Decisions -/

/-- What a node does, or does not, beside sending messages.
From: 29.531 5, 29.531 6 -/
inductive NssfChoice where
  /-- The node offers a service of the NSSF. `about`: its name, such as "Nnssf_NSSelection". -/
  | offersService
  /-- For something that it does towards the NSSF, or the NSSF towards its consumers, the node uses the service operation that is defined for this. `about`: what it does, one of the purposes of `operationPurposes`. -/
  | usesOperation
  /-- The node retrieves slice information from the NSSF during a procedure. `about`: the procedure, one of `getProcedures`. -/
  | usesGetDuring
  /-- The consumer finds the address of an NSSF. `about`: which NSSF and how, one of `nssfDiscoveries`. -/
  | findsNssf
  /-- The node subscribes to the replacement of slices or of slice instances at an NSSF. `about`: "NSSF of the serving PLMN" or "NSSF of the home PLMN". -/
  | subscribesAt
  /-- The consumer modifies a subscription that exists. -/
  | modifiesSubscription
  /-- The NSSF asks the NRF for the target AMF set. -/
  | queriesNrf
  /-- The NSSF leaves an overloaded slice out of an attribute of its answer. `about`: the name of the attribute. -/
  | excludesOverloaded
  /-- The NSSF puts an overloaded slice, which it excluded, in an attribute of its answer. `about`: the name of the attribute. -/
  | listsOverloaded
  /-- The NSSF restricts the Configured NSSAI that it gives by the NSSRGs of the subscription. -/
  | restrictsConfigured
  /-- The consumer uses an attribute of the answer for what it is meant for. `about`: its name, one of `attributeUses`. -/
  | usesAttribute
  /-- The consumer gives the absence of an attribute the meaning that the text defines. `about`: the attribute, one of `absentMeanings`. -/
  | readsAbsence
  /-- The consumer ignores the attribute `homePlmnId` of a restriction. -/
  | ignoresHomePlmn
  /-- The node does something as another clause or document says. `about`: the clause, one of `nssfCommonClauses`. -/
  | followsClause
  /-- The node supports gzip coding. `about`: "requests", "responses", or "indication in Accept-Encoding". -/
  | supportsGzip
  /-- The node supports a content type of an API. `about`: the API name and the media type. -/
  | supportsContentType
  /-- The node supports a feature of an API. `about`: the API name and the feature, such as "nnssf-nsselection ES3XX". -/
  | supportsFeature
  /-- The node supports what a feature consists of. `about`: the API name and the feature. -/
  | actsOnFeature
  /-- Before it uses the API, the consumer obtains an access token from the NRF. `about`: the API name. -/
  | obtainsTokenFirst
  /-- The NSSF makes in what it stores the change that an accepted request asks for. `about`: one of `storedChanges`. -/
  | makesChange
  /-- The NSSF gives the same expiry time to many subscriptions. -/
  | repeatsExpiry
  /-- The consumer creates a new subscription after the old one expired. -/
  | subscribesAnew
  /-- The consumer deletes the representation of the subscription that it has. -/
  | deletesCopy
  /-- The NSSF notifies an event to a consumer. `about`: the event type, such as "SNSSAI_STATUS_CHANGE_REPORT". -/
  | notifies
  /-- The consumer replaces the authorized availability data that it has by those of a notification. -/
  | replacesStored
  /-- The consumer removes the authorized availability data that it has from the NSSF. -/
  | removesStored
  /-- The consumer finds the subscription of a notification by the attribute `subscriptionId`. -/
  | correlates
deriving DecidableEq

/-! ## Acts -/

/-- What a node does or knows, beside what `SbiAct` says.
* `chooses exchange choice about circumstances b`: it does this, or it does not, in these circumstances. `exchange` is the message that gives the occasion, `0` if there is none: what the node knows of it counts too. It changes nothing in what is remembered.
* `knows exchange circumstances`: what it knows of the exchange, told before the message that it sends in it. What is said of a circumstance replaces what was said before of the same one; the others stay.
* `intends exchange op`: the client means this operation by the request with this number, whatever its form is. It is told before the request, and stays for the response.
* `goesOnFrom exchange before`: the request with this number concerns the subscription that this earlier exchange created. It is told before the request, by the node that sends it.
From: none, it gathers what 29.531 says can happen to a node -/
inductive NssfAct where
  | chooses (exchange : Nat) (choice : NssfChoice) (about : String) (circumstances : List (NssfCondition × Bool)) (b : Bool)
  | knows (exchange : Nat) (circumstances : List (NssfCondition × Bool))
  | intends (exchange : Nat) (op : NssfOp)
  | goesOnFrom (exchange before : Nat)
deriving DecidableEq

/-! ## As lines of a capture -/

def NssfOp.all : List NssfOp := [
  .getSliceInformation, .putAvailability, .patchAvailability, .deleteAvailability, .subscribeToEvents, .patchSubscription, .deleteSubscription, .notifyEvents, .askOptions]
instance : Packs NssfOp := packsIn NssfOp.all .getSliceInformation
def NssfCondition.all : List NssfCondition := [
  .duringInitialRegistration, .duringMobilityRegistration, .duringHandoverFromEps, .duringIdleMobilityFromEps, .duringHandoverIn5gs, .duringPduSession, .duringConfigurationUpdate, .duringPdnConnection,
  .forOtherPurpose, .indirectSharing, .toServingNssf, .toHomeNssf, .roaming, .localBreakout, .homeRouted, .wantsSliceSelection, .wantsSliceMapping, .nativeGuti, .allowedKnownHere, .allowedKnownThere, .registeredThere,
  .defaultConfiguredIndicated, .subscriptionChanged, .ueSupportsNssrg, .ueSupportsNsag, .allSlicesAsked, .redirectionNeeded, .supportsSomeFeature, .succeeded, .requestedNotValid, .noneRequestedPermitted,
  .defaultAvailable, .nsagAvailable, .reallocatesThroughRan, .emptyAfterUpdate, .noSliceFound, .notAuthorized, .snssaiNotSupported, .availabilityUnknown, .subscriptionUnknown, .noEventSupported, .contextMissing,
  .callbackUnknown, .redirects, .toAnotherOfTheSet, .homeSnssaiMeant, .forAllSnssais, .forAllNsis, .forAllTaisOfTheSet, .knowsOnssaiSupport, .expiryNeeded, .authorizedAvailable, .availabilityChanged, .nsiUnavailable,
  .snssaiUnavailable, .snssaiAvailableAgain, .validityChanged, .noneAuthorizedAnywhere, .subscriberSupportsEanan, .subscribedToIt, .causedByThisConsumer, .subscriptionExpired, .homeNssfNotified, .wantsToGoOn,
  .amfSetUnknown, .featureSupported, .ownSubscription, .attributeAbsent, .needsIt, .oauthRequired, .allPlmnsRestricted, .overloaded, .emptyListReceived, .sharedCallback, .nearCongestion, .oauthUsed]
instance : Packs NssfCondition := packsIn NssfCondition.all .succeeded
def NssfChoice.all : List NssfChoice := [
  .offersService, .usesOperation, .usesGetDuring, .findsNssf, .subscribesAt, .modifiesSubscription, .queriesNrf, .excludesOverloaded, .listsOverloaded, .restrictsConfigured, .usesAttribute, .readsAbsence,
  .ignoresHomePlmn, .followsClause, .supportsGzip, .supportsContentType, .supportsFeature, .actsOnFeature, .obtainsTokenFirst, .makesChange, .repeatsExpiry, .subscribesAnew, .deletesCopy, .notifies, .replacesStored,
  .removesStored, .correlates]
instance : Packs NssfChoice := packsIn NssfChoice.all .notifies

def NssfAct.words : NssfAct → String
  | .chooses .. => "NSSF chooses"
  | .knows .. => "NSSF knows"
  | .intends .. => "NSSF intends"
  | .goesOnFrom .. => "NSSF goes on from"
def NssfAct.data : NssfAct → Octets
  | .chooses e c a l b => join [pack e, pack c, pack a, pack l, pack b]
  | .knows e l => join [pack e, pack l]
  | .intends e o => join [pack e, pack o]
  | .goesOnFrom e f => join [pack e, pack f]
def NssfAct.ofWords (words : String) (o : Octets) : Option NssfAct :=
  let l := partsOf o
  match words with
  | "NSSF chooses" => some (.chooses (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
  | "NSSF knows" => some (.knows (part l 0) (part l 1))
  | "NSSF intends" => some (.intends (part l 0) (part l 1))
  | "NSSF goes on from" => some (.goesOnFrom (part l 0) (part l 1))
  | _ => none
instance : Said NssfAct := ⟨NssfAct.words, NssfAct.data, NssfAct.ofWords⟩

/-! What is said is read back as it was said. -/

example : ∀ a ∈ ([.knows 7 [(.succeeded, true), (.roaming, false)], .intends 8 .askOptions, .goesOnFrom 9 8] : List NssfAct), NssfAct.ofWords a.words a.data = some a := by decide +kernel
example : ∀ c ∈ NssfChoice.all, NssfAct.ofWords "NSSF chooses" (NssfAct.chooses 7 c "a" [(.succeeded, false)] true).data = some (.chooses 7 c "a" [(.succeeded, false)] true) := by decide +kernel
example : ∀ c ∈ NssfCondition.all, NssfAct.ofWords "NSSF knows" (NssfAct.knows 7 [(c, true)]).data = some (.knows 7 [(c, true)]) := by decide +kernel
example : ∀ o ∈ NssfOp.all, NssfAct.ofWords "NSSF intends" (NssfAct.intends 7 o).data = some (.intends 7 o) := by decide +kernel

end FiveG.Nssf
