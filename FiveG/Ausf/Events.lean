import FiveG.Sbi.Events

/-! What can happen at an AUSF and around it, beside the messages and acts of `FiveG/Sbi/Events.lean`: the circumstances that a node knows, the decisions that it takes, and the operations that it uses (29.509).

A course of events about the AUSF is one of the service based interfaces: nodes are told with `SbiAct.configured`, an AUSF with the NF type "AUSF", an SCP and a SEPP with their kind; requests and responses are messages of `FiveG/Sbi/Events.lean`, with their facts. The acts below are added to them, in lines `inside` whose words begin with `AUSF`; the rules on HTTP do not see them.

What is said between nodes in the facts `known thing value` has these things, beside those of `FiveG/Sbi/Events.lean`. What is not said is not judged.
* `"PLMN selected by the UE"`, written `"999-01"`: the PLMN that the UE chose, known by the serving AMF.
* `"authentication method from the UDM"`: the value of AuthType that fits what the UDM gave, such as `"5G_AKA"`.
* `"RES* received from the UE"`: the RES* that the AMF received, in hexadecimal digits. `"EAP packet received from the UE"`: the EAP packet that the AMF received, in base64.
* `"routing indicator of the UE"`: its digits.
* `"single NSSAI of the subscription"`, `"default single NSSAI of the subscription"`: each S-NSSAI, written `"1"` or `"1-0000ab"`.
* `"preferred PLMN"`: each preferred PLMN that the steering information gives, written `"999-01"`, from the highest priority to the lowest.
* `"AUSF that authenticated the UE"`, `"AUSF with the latest KAUSF"`: the NF instance ID of this AUSF.
* `"feature that the peer lacks"`: the name of each feature of the API that the sender knows not to be supported by the other side. -/
namespace FiveG.Ausf
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack packsIn join partsOf part Said)
open FiveG.Sbi

/-! ## Operations -/

/-- The operations of the services of the AUSF, one for each kind of request.
From: 29.509 5.2.2.1, 29.509 5.3.2.1, 29.509 5.4.2.1, 29.509 6.1.3.1, 29.509 6.2.3.1, 29.509 6.3.3.1 -/
inductive AusfOp where
  /-- Start of the authentication of a UE: POST on the collection of UE authentications. -/
  | authenticate
  /-- Clearing of a security context: the custom operation `deregister`. -/
  | deregister
  /-- Confirmation of 5G AKA: PUT of the RES*. -/
  | confirmAka
  /-- Removal of the result of a 5G AKA authentication: DELETE of its confirmation. -/
  | removeAkaResult
  /-- One step of an EAP session: POST of an EAP packet. -/
  | continueEap
  /-- Removal of the result of an EAP authentication: DELETE of the EAP session. -/
  | removeEapResult
  /-- Authentication of an FN-RG registered through a W-AGF. -/
  | authenticateRg
  /-- Start of the authentication of a 5G ProSe Remote UE or End UE. -/
  | authenticateProse
  /-- One step of the EAP session of such a UE. -/
  | continueProse
  /-- Removal of the result of such an authentication. -/
  | removeProseResult
  /-- Computation of the material that protects the steering of roaming: the custom operation `ue-sor`. -/
  | protectSor
  /-- Computation of the material that protects a UE parameters update: the custom operation `ue-upu`. -/
  | protectUpu
deriving DecidableEq

/-! ## Circumstances -/

/-- A circumstance that a node knows when it sends a message or takes a decision. It is given with whether it holds; what is not given is not known.
From: 29.509 5, 29.509 6 -/
inductive AusfCondition where
  /-- The node has to do what the operation, or the thing that `about` names, is for. -/
  | needsIt
  /-- What the request asks for was done. -/
  | succeeded
  /-- A subresource of this kind already exists for the same UE, and for the same serving network when the kind is one of the UE authentications. -/
  | subresourceExists
  /-- The AUSF has read the content of the subresource, or the EAP exchanges on it are over. -/
  | subresourceUsed
  /-- The AUSF accepted a DELETE of the result of an authentication. -/
  | removalAccepted
  /-- The AMF purges the data of the subscriber after the UE deregistered. -/
  | purgedAfterDeregistration
  /-- The NAS security mode control failed after a successful authentication in the registration. -/
  | securityModeFailed
  /-- The authentication of a 5G ProSe Remote UE or End UE failed. -/
  | proseAuthenticationFailed
  /-- The UE was authenticated again, in the same or in another serving network, through another AUSF instance. -/
  | authenticatedViaAnotherAusf
  /-- The UE is no longer registered, over any access type and in any serving network. -/
  | noLongerRegistered
  /-- The security context concerned holds the latest KAUSF of the UE. -/
  | holdsLatestKausf
  /-- The UE is also connected through another serving network. -/
  | connectedElsewhere
  /-- The AUSF received a request to authenticate a UE, with its SUPI or SUCI. -/
  | ueAuthenticationAsked
  /-- The AUSF received a request to authenticate a 5G ProSe UE with its SUCI. -/
  | proseWithSuci
  /-- The AUSF received a request to authenticate a 5G ProSe UE with a CP-PRUK ID. -/
  | proseWithPrukId
  /-- The request is for an FN-RG that registers through a W-AGF. -/
  | fnRgRegistration
  /-- The UE is served in the case of Indirect Network Sharing, in the network of the hosting operator. -/
  | indirectSharing
  /-- The network is a private network. -/
  | privateNetwork
  /-- The device is an N5GC device behind a cable RG in a private network, or the deployment uses wireline access. -/
  | n5gcOrWireline
  /-- The UE accesses an SNPN with credentials of a Credentials Holder that has an AAA server. -/
  | credentialsHolderWithAaa
  /-- The stage 3 of EAP-TLS in annex B of 29.509 is supported. -/
  | annexBSupported
  /-- Annex U of 33.501, on EAP-TTLS, is supported. -/
  | annexUSupported
  /-- The request for SoR protection has no SoR Header. -/
  | sorHeaderAbsent
  /-- The counter of the protection, tied to the KAUSF of the UE, is about to wrap around. -/
  | counterAboutToWrap
  /-- A new KAUSF was generated for the UE since the counter was about to wrap around. -/
  | newKausf
  /-- The UDM received a routing ID to be updated in the UE. -/
  | routingIdReceived
  /-- The request for UPU protection has `upuTransparentInfo`. -/
  | transparentInfoPresent
  /-- The feature that `about` names is supported. -/
  | featureSupported
  /-- OAuth 2.0 is used for the access to the API. -/
  | oauthUsed
  /-- The UE was not reached, and the AMF never received the RES*. -/
  | ueNotReached
  /-- The comparison of HRES* with HXRES* failed in the AMF. -/
  | hresMismatch
  /-- The UE told of an authentication failure, such as a failure of synchronization or of MAC. -/
  | failureFromUe
  /-- The UE gave no EAP packet to the AMF. -/
  | noEapPacketFromUe
  /-- Both the AUSF and the UE indicated the use of protected results of success, as RFC 9048 describes them. -/
  | protectedResults
  /-- The AUSF authenticated the UE. -/
  | ueAuthenticated
  /-- The UDM gave the indication that the MSK is needed. -/
  | mskIndicated
  /-- The consumer gave a SUCI, not a SUPI, when it asked for the authentication. -/
  | suciGiven
  /-- The authentication is part of the onboarding of a UE in an SNPN. -/
  | snpnOnboarding
  /-- The authentication is for an N5GC device. -/
  | n5gcDevice
  /-- Non-Seamless WLAN Offload applies: the consumer is an NSWOF. -/
  | nswoApplied
  /-- The Disaster Roaming service applies. -/
  | disasterRoaming
  /-- The authentication is for the onboarding of the UE. -/
  | onboarding
  /-- The authentication is for an AUN3 device behind an RG. -/
  | aun3Device
  /-- The W-AGF authenticated the FN-RG. -/
  | authenticatedByWagf
  /-- The FN-RG does not have to be authenticated. -/
  | authNotRequired
  /-- The list of preferred PLMNs with access technologies in the USIM does not have to change. -/
  | noChangeNeeded
  /-- The AUSF supports receiving the information of the protection as transparent containers. -/
  | ausfSupportsTransparent
  /-- The routing indicator in the UE has to be updated. -/
  | routingIndicatorToUpdate
  /-- The Default Configured NSSAI in the UE has to be updated. -/
  | defaultNssaiToUpdate
  /-- The sender supports at least one of the features that the API defines. -/
  | supportsSomeFeature
  /-- The request has an error in its input parameters. -/
  | badInput
  /-- The UE may not be authenticated. -/
  | notAllowed
  /-- The serving network is not authorized. -/
  | servingNetworkNotAuthorized
  /-- The user cannot be authenticated with this method, as when only SIM data are there. -/
  | authenticationRejected
  /-- The identifier of the public key of the home network is not valid. -/
  | invalidKeyIdentifier
  /-- The SUCI cannot be decrypted with the data received. -/
  | invalidSchemeOutput
  /-- The user does not exist in the home PLMN. -/
  | userUnknown
  /-- An internal error of the server prevents what is asked. -/
  | internalError
  /-- The UDM could not generate the authentication vector asked for. -/
  | avGenerationProblem
  /-- The home PLMN does not support the protection scheme received. -/
  | schemeUnsupported
  /-- The AUSF finds no resource for the URI that the consumer gave. -/
  | contextUnknown
  /-- No answer came from a remote peer, such as the UDM. -/
  | noUpstreamAnswer
  /-- A problem of the network prevents what is asked. -/
  | networkFailure
  /-- The receiver of the request sends its client to another instance. -/
  | redirects
  /-- The new target is another AUSF of the same AUSF set. -/
  | toAnotherOfTheSet
deriving DecidableEq

/-! ## Decisions -/

/-- What a node does, or does not, beside sending messages.
From: 29.509 5, 29.509 6 -/
inductive AusfChoice where
  /-- The node offers a service of the AUSF. `about`: its name, such as "Nausf_UEAuthentication". -/
  | offersService
  /-- The AUSF gives its services in a scenario of SNPN. `about`: one of `snpnScenarios`. -/
  | servesScenario
  /-- For something that it does, the node uses the service operation that is defined for this. `about`: one of the purposes of `operationPurposes`. -/
  | usesOperation
  /-- The AUSF retrieves data from another NF. `about`: what and from where, one of `retrievals`. -/
  | retrievesData
  /-- The AUSF authenticates the UE itself. -/
  | authenticatesUe
  /-- The AUSF creates a subresource. `about`: its name, such as "eap-session". -/
  | createsSubresource
  /-- The AUSF keeps a subresource. `about`: its name. -/
  | keepsSubresource
  /-- The AUSF asks the UDM, with a DELETE, to remove the result of the authentication of the UE. -/
  | removesResultAtUdm
  /-- The AMF asks the AUSF to remove the result of an authentication. `about`: the subresource concerned. -/
  | removesResult
  /-- The consumer asks the AUSF to clear a security context of the UE. -/
  | requestsContextDeletion
  /-- The AUSF authenticates with this EAP method. `about`: "EAP-TLS" or "EAP-TTLS". -/
  | usesEapMethod
  /-- What the AUSF does with the SoR Header. `about`: "input of the MAC" or "built from the request". -/
  | handlesSorHeader
  /-- The AUSF gives the protection of this service to the UE. `about`: "SoR" or "UPU". -/
  | protectsForUe
  /-- The UDM puts the routing ID into a secured packet with the services of the Nspaf. -/
  | usesNspaf
  /-- The AUSF uses `upuDataList` of the request. -/
  | readsUpuDataList
  /-- The node gives the absence of an attribute the meaning that the text defines. `about`: the attribute. -/
  | readsAbsence
  /-- The node does something as another clause or document says. `about`: the clause, one of `ausfCommonClauses`. -/
  | followsClause
  /-- The node supports a content type of an API. `about`: the API name and the media type. -/
  | supportsContentType
  /-- The node supports a feature of an API. `about`: the API name and the feature, such as "nausf-auth ES3XX". -/
  | supportsFeature
  /-- The node supports what a feature consists of. `about`: the API name and the feature. -/
  | actsOnFeature
  /-- Before it uses the API, the consumer obtains an access token from the NRF. `about`: the API name. -/
  | obtainsTokenFirst
  /-- The access of the consumer to the API is authorized with OAuth 2.0, with the grant of client credentials and the NRF as authorization server. `about`: the API name. -/
  | usesOauth
  /-- The node keeps a response in a cache. `about`: which response. -/
  | cachesAnswer
deriving DecidableEq

/-! ## Acts -/

/-- What a node does or knows, beside what `SbiAct` says.
* `chooses exchange choice about circumstances b`: it does this, or it does not, in these circumstances. `exchange` is the message that gives the occasion, `0` if there is none: what the node knows of it counts too. It changes nothing in what is remembered.
* `knows exchange circumstances`: what it knows of the exchange, told before the message that it sends in it. What is said of a circumstance replaces what was said before of the same one; the others stay.
* `intends exchange op`: the client means this operation by the request with this number, whatever its form is. It is told before the request, and stays for the response.
* `goesOnFrom exchange before`: the request with this number goes on from the answer of this earlier exchange, which created the resource or gave the link. It is told before the request, by the node that sends it.
From: none, it gathers what 29.509 says can happen to a node
Differs: FiveG.Nssf.NssfAct, the acts around another service, with its own choices, circumstances and operations -/
inductive AusfAct where
  | chooses (exchange : Nat) (choice : AusfChoice) (about : String) (circumstances : List (AusfCondition × Bool)) (b : Bool)
  | knows (exchange : Nat) (circumstances : List (AusfCondition × Bool))
  | intends (exchange : Nat) (op : AusfOp)
  | goesOnFrom (exchange before : Nat)
deriving DecidableEq

/-! ## As lines of a capture -/

def AusfOp.all : List AusfOp := [
  .authenticate, .deregister, .confirmAka, .removeAkaResult, .continueEap, .removeEapResult, .authenticateRg, .authenticateProse, .continueProse, .removeProseResult, .protectSor, .protectUpu]
instance : Packs AusfOp := packsIn AusfOp.all .authenticate
def AusfCondition.all : List AusfCondition := [
  .needsIt, .succeeded, .subresourceExists, .subresourceUsed, .removalAccepted, .purgedAfterDeregistration, .securityModeFailed, .proseAuthenticationFailed, .authenticatedViaAnotherAusf,
  .noLongerRegistered, .holdsLatestKausf, .connectedElsewhere, .ueAuthenticationAsked, .proseWithSuci, .proseWithPrukId, .fnRgRegistration, .indirectSharing, .privateNetwork, .n5gcOrWireline,
  .credentialsHolderWithAaa, .annexBSupported, .annexUSupported, .sorHeaderAbsent, .counterAboutToWrap, .newKausf, .routingIdReceived, .transparentInfoPresent, .featureSupported, .oauthUsed,
  .ueNotReached, .hresMismatch, .failureFromUe, .noEapPacketFromUe, .protectedResults, .ueAuthenticated, .mskIndicated, .suciGiven, .snpnOnboarding, .n5gcDevice, .nswoApplied, .disasterRoaming,
  .onboarding, .aun3Device, .authenticatedByWagf, .authNotRequired, .noChangeNeeded, .ausfSupportsTransparent, .routingIndicatorToUpdate, .defaultNssaiToUpdate, .supportsSomeFeature, .badInput,
  .notAllowed, .servingNetworkNotAuthorized, .authenticationRejected, .invalidKeyIdentifier, .invalidSchemeOutput, .userUnknown, .internalError, .avGenerationProblem, .schemeUnsupported,
  .contextUnknown, .noUpstreamAnswer, .networkFailure, .redirects, .toAnotherOfTheSet]
instance : Packs AusfCondition := packsIn AusfCondition.all .succeeded
def AusfChoice.all : List AusfChoice := [
  .offersService, .servesScenario, .usesOperation, .retrievesData, .authenticatesUe, .createsSubresource, .keepsSubresource, .removesResultAtUdm, .removesResult, .requestsContextDeletion,
  .usesEapMethod, .handlesSorHeader, .protectsForUe, .usesNspaf, .readsUpuDataList, .readsAbsence, .followsClause, .supportsContentType, .supportsFeature, .actsOnFeature, .obtainsTokenFirst, .usesOauth, .cachesAnswer]
instance : Packs AusfChoice := packsIn AusfChoice.all .offersService

def AusfAct.words : AusfAct → String
  | .chooses .. => "AUSF chooses"
  | .knows .. => "AUSF knows"
  | .intends .. => "AUSF intends"
  | .goesOnFrom .. => "AUSF goes on from"
def AusfAct.data : AusfAct → Octets
  | .chooses e c a l b => join [pack e, pack c, pack a, pack l, pack b]
  | .knows e l => join [pack e, pack l]
  | .intends e o => join [pack e, pack o]
  | .goesOnFrom e f => join [pack e, pack f]
def AusfAct.ofWords (words : String) (o : Octets) : Option AusfAct :=
  let l := partsOf o
  match words with
  | "AUSF chooses" => some (.chooses (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
  | "AUSF knows" => some (.knows (part l 0) (part l 1))
  | "AUSF intends" => some (.intends (part l 0) (part l 1))
  | "AUSF goes on from" => some (.goesOnFrom (part l 0) (part l 1))
  | _ => none
instance : Said AusfAct := ⟨AusfAct.words, AusfAct.data, AusfAct.ofWords⟩

/-! What is said is read back as it was said. -/

example : ∀ a ∈ ([.knows 7 [(.succeeded, true), (.n5gcDevice, false)], .intends 8 .protectUpu, .goesOnFrom 9 8] : List AusfAct), AusfAct.ofWords a.words a.data = some a := by decide +kernel
example : ∀ c ∈ AusfChoice.all, AusfAct.ofWords "AUSF chooses" (AusfAct.chooses 7 c "a" [(.succeeded, false)] true).data = some (.chooses 7 c "a" [(.succeeded, false)] true) := by decide +kernel
example : ∀ c ∈ AusfCondition.all, AusfAct.ofWords "AUSF knows" (AusfAct.knows 7 [(c, true)]).data = some (.knows 7 [(c, true)]) := by decide +kernel
example : ∀ o ∈ AusfOp.all, AusfAct.ofWords "AUSF intends" (AusfAct.intends 7 o).data = some (.intends 7 o) := by decide +kernel

end FiveG.Ausf
