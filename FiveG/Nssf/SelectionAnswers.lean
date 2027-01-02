import FiveG.Nssf.SelectionRequests

/-! What the NSSF answers to a successful request for slice information: which attributes are there, which are left out, and what they say (29.531 5.2.2.2, 6.1.6.2). The request that is answered is read with its answer. -/
namespace FiveG.Nssf
open FiveG.Sbi
open FiveG.Nrf (textAt elementsAt isTrue objectsIn)

/-! ## What was asked -/

/-- The NSSF answers 200 to a request for slice information. -/
def givesSlices {a : String} (x : NssfSent a) : Bool := x.answersTo [.getSliceInformation] && x.byNssf && x.status == 200
def mappingAsked {a : String} (x : NssfSent a) : Bool := isTrue (registrationInfo x) "requestMapping"
/-- The request has the Requested NSSAI and the subscribed S-NSSAIs. -/
def slicesAsked {a : String} (x : NssfSent a) : Bool := (selectionInfo x).has "requestedNssai" && (selectionInfo x).has "subscribedNssai"
/-- The request is for the selection of slices, in a registration, a handover or a UE configuration update, and not for a mapping. -/
def selectionAsked {a : String} (x : NssfSent a) : Bool := (x.query.has "slice-info-request-for-registration" || x.query.has "slice-info-request-for-ue-cu") && !mappingAsked x
/-- The request gives the rejected S-NSSAIs of the registration area without Requested NSSAI: the AMF looks for a Target NSSAI only. -/
def targetAsked {a : String} (x : NssfSent a) : Bool := (updateInfo x).has "rejectedNssaiRa" && !(updateInfo x).has "requestedNssai"

/-- The services of the NRF for which an object says in `nrfOauth2Required` that OAuth 2.0 is required, or that it is not. -/
def servicesWith (required : Bool) (l : List (String × Json)) : List String := l.filterMap fun (k, v) => match v with | .bool c => if c == required then some k else none | _ => none
def oauthServices (required : Bool) (o : Json) : List String := (o.values "nrfOauth2Required").flatMap fun v => match v with | .object l => servicesWith required l | _ => []

/-! ## Attributes that a condition asks for -/

/-- The attributes that the answer has to have, from what the request had and what the NSSF knows. -/
def dueInAnswer {a : String} (x : NssfSent a) : List String :=
  let info := selectionInfo x; let j := x.json
  let permitted := !info.has "requestedNssai" && !info.has "mappingOfNssai" || x.is .noneRequestedPermitted
  (if mappingAsked x || (selectionAsked x && !targetAsked x && (slicesAsked x || x.query.has "slice-info-request-for-ue-cu" || (permitted && x.is .defaultAvailable))) then ["allowedNssaiList"] else []) ++
  (if (selectionAsked x && (!info.has "requestedNssai" || x.is .requestedNotValid || x.query.has "slice-info-request-for-ue-cu")) || isTrue info "defaultConfiguredSnssaiInd" then ["configuredNssai"] else []) ++
  (if x.query.has "slice-info-request-for-pdu-session" then ["nsiInformation"] else []) ++
  (if isTrue info "nsagSupported" && x.is .nsagAvailable then ["nsagInfos"] else []) ++
  (if x.query.has "slice-info-request-for-pdn-connection" then ["mappingOfNssai"] else []) ++
  (if x.query.has "slice-info-request-for-other-purpose" then ["snssaiInfoRspData"] else []) ++
  if !(oauthServices true j).isEmpty then ["nrfAmfSetAccessTokenUri"] else []

/-- The answer 200 to a request for slice information has its conditional attributes when their condition holds (`dueInAnswer`). `allowedNssaiList`: the request had the Requested NSSAI and the subscribed S-NSSAIs; or it asked for a mapping; or it had neither Requested NSSAI nor mapping, or none of the requested S-NSSAIs is permitted, while a default subscribed S-NSSAI is available in the tracking area; or it was for a UE configuration update. `configuredNssai`: slices were to be selected without Requested NSSAI, or with an S-NSSAI in it that the serving PLMN does not know; or the request asked for it by `defaultConfiguredSnssaiInd`; or it was for a UE configuration update. `nsiInformation`: the request was for a PDU session, at either NSSF. `nsagInfos`: the UE supports NSAG and the NSSF has the information. `mappingOfNssai`: the request was for a PDN connection. `snssaiInfoRspData`: it was for another purpose. `nrfAmfSetAccessTokenUri`: `nrfOauth2Required` is true for a service. Not judged: the Allowed NSSAI when the AMF gives rejected S-NSSAIs to obtain a Target NSSAI, because the text disagrees with itself there. -/
abbrev conditionalAttributesOfTheAnswerAreGiven : Rule (NssfSent "conditional attributes of an answer") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ dueInAnswer x ≠ []
  demands x := ∀ n ∈ dueInAnswer x, x.json.has n = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\"}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalAttributesOfTheAnswerAreGiven.watch : Watch conditionalAttributesOfTheAnswerAreGiven where read := nssfMessages "conditional attributes of an answer"

/-- The answer 200 to a request of slice selection for a registration, which had the Requested NSSAI and the subscribed S-NSSAIs, has the Allowed NSSAI and either the target AMF set or the list of candidate AMFs. An answer with a Target NSSAI is not judged, because these attributes are left out of it. -/
abbrev selectionAnswerNamesTheAmfs : Rule (NssfSent "least content of a slice selection answer") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ x.query.has "slice-info-request-for-registration" = true ∧ selectionAsked x = true ∧ slicesAsked x = true ∧ x.json.has "targetNssai" = false
  demands x := x.json.has "allowedNssaiList" = true ∧ (x.json.has "targetAmfSet" = true ∨ x.json.has "candidateAmfList" = true)
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\"}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionAnswerNamesTheAmfs.watch : Watch selectionAnswerNamesTheAmfs where read := nssfMessages "least content of a slice selection answer"

/-- An NSSF of a PLMN that reallocates the AMF through the RAN, with the REROUTE NAS REQUEST of NGAP, gives the target AMF set in its answer to a request of slice selection for a registration. An answer with a Target NSSAI is not judged. -/
abbrev reallocationNeedsTheAmfSet : Rule (NssfSent "AMF set for a reallocation") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩]
  strength := .should
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ x.is .reallocatesThroughRan = true ∧ x.query.has "slice-info-request-for-registration" = true ∧ selectionAsked x = true ∧ slicesAsked x = true ∧ x.json.has "targetNssai" = false
  demands x := x.json.has "targetAmfSet" = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\"}", told := [(.reallocatesThroughRan, true)] }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"candidateAmfList\":[\"54804518-4191-46b3-955c-ac631f953ed9\"]}", told := [(.reallocatesThroughRan, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reallocationNeedsTheAmfSet.watch : Watch reallocationNeedsTheAmfSet where read := nssfMessages "AMF set for a reallocation"

/-- The answer to a request with `requestMapping` set to true has neither a target AMF set, nor candidate AMFs, nor information on a slice instance. -/
abbrev mappingAnswerHasNoAmf : Rule (NssfSent "attributes left out of a mapping") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ mappingAsked x = true
  demands x := ∀ n ∈ ["targetAmfSet", "candidateAmfList", "nsiInformation"], x.json.has n = false
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"sNssaiForMapping\":[{\"sst\":2}],\"requestMapping\":true}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1},\"mappedHomeSnssai\":{\"sst\":2}}],\"accessType\":\"3GPP_ACCESS\"}]}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"sNssaiForMapping\":[{\"sst\":2}],\"requestMapping\":true}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1},\"mappedHomeSnssai\":{\"sst\":2}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingAnswerHasNoAmf.watch : Watch mappingAnswerHasNoAmf where read := nssfMessages "attributes left out of a mapping"

/-! ## Attributes that a condition allows -/

/-- An optional attribute of the answer: whether it is there, and whether its condition holds, `none` if this is not known. -/
def optionalInAnswer {a : String} (x : NssfSent a) : List (Bool × Option Bool) :=
  let j := x.json; let info := selectionInfo x
  let rejection : Option Bool := if slicesAsked x then some true else if info.has "sNssaiForMapping" then nssfSays x.told .roaming else some false
  let instances := (elementsAt j "allowedNssaiList").flatMap (elementsAt · "allowedSnssaiList") ++ elementsAt j "configuredNssai"
  let nsi := j.values "nsiInformation" ++ instances.flatMap (elementsAt · "nsiInformationList")
  [(j.has "targetAmfSet", if mappingAsked x then none else some (slicesAsked x)), (j.has "candidateAmfList", if mappingAsked x then none else some (slicesAsked x)), (j.has "rejectedNssaiInPlmn", rejection), (j.has "rejectedNssaiInTa", rejection),
    (j.has "nrfAmfSet", some (j.has "targetAmfSet")), (j.has "nrfOauth2Required", some (j.has "nrfAmfSet" || j.has "nrfAmfSetNfMgtUri")), (j.has "targetAmfServiceSet", if slicesAsked x then some true else none),
    (j.has "nrfAmfSetAccessTokenUri", if j.has "nrfAmfSet" then some true else none), (j.has "targetNssai", some ((info.has "requestedNssai" && x.query.has "tai") || (updateInfo x).has "rejectedNssaiRa")),
    (instances.any (·.has "nsiInformationList"), if instances.isEmpty then none else some true), (instances.any (·.has "mappedHomeSnssai"), if instances.isEmpty then none else some true)] ++
  if nsi.isEmpty then [] else [(nsi.any (·.has "nsiId"), some true), (nsi.any (·.has "nrfAccessTokenUri"), some true), (nsi.any (·.has "nrfOauth2Required"), some (nsi.any fun n => n.has "nrfId" || n.has "nrfNfMgtUri"))]

/-- The answer 200 to a request for slice information may have its optional attributes (`optionalInAnswer`). If the request had the Requested NSSAI and the subscribed S-NSSAIs: the target AMF set, the candidate AMFs, the target AMF service set, and the S-NSSAIs rejected in the PLMN or in the tracking area; these last two also if the request had S-NSSAIs to map for a roaming UE. With the target AMF set: the discovery URI of the NRF for it. With a discovery or a management URI: the token URI and whether OAuth 2.0 is required. If the request had the Requested NSSAI and the TAI, or rejected S-NSSAIs of the registration area: the Target NSSAI. In an allowed S-NSSAI: its slice instances; there and in a configured one: the S-NSSAI of the HPLMN. With a slice instance: its identity, the token URI, and whether OAuth 2.0 is required. -/
abbrev optionalAttributesOfTheAnswerMayBeGiven : Rule (NssfSent "optional attributes of an answer") where
  sources := [⟨"29.531", "5.2.2.2.1"⟩, ⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.5"⟩, ⟨"29.531", "6.1.6.2.7"⟩, ⟨"29.531", "6.1.6.2.12"⟩]
  strength := .may
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ ∃ p ∈ optionalInAnswer x, p.2 = some true
  demands x := ∃ p ∈ optionalInAnswer x, p.2 = some true ∧ p.1 = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\",\"rejectedNssaiInTa\":[{\"sst\":3}]}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf1.example.com/nnrf-disc/v1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfTheAnswerMayBeGiven.watch : Watch optionalAttributesOfTheAnswerMayBeGiven where read := nssfMessages "optional attributes of an answer"

/-- The answer 200 to a request for slice information does not have an optional attribute whose condition does not hold (`optionalInAnswer`): neither target AMF set nor candidate AMFs without Requested NSSAI and subscribed S-NSSAIs in the request; no rejected S-NSSAIs without these, unless the request had S-NSSAIs to map for a roaming UE; no `nrfAmfSet` without the target AMF set; no `nrfOauth2Required` for the AMF set without a discovery or management URI; no Target NSSAI unless the request had the Requested NSSAI and the TAI, or rejected S-NSSAIs of the registration area. -/
abbrev optionalAttributesOfTheAnswerStayInTheirCase : Rule (NssfSent "optional attributes of an answer out of their case") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ ∃ p ∈ optionalInAnswer x, p.2 = some false
  demands x := ∀ p ∈ optionalInAnswer x, p.2 = some false → p.1 = false
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf1.example.com/nnrf-disc/v1\",\"nrfNfMgtUri\":\"https://nrf1.example.com/nnrf-nfm/v1\"}}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"nrfAmfSet\":\"https://nrf1.example.com/nnrf-disc/v1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfTheAnswerStayInTheirCase.watch : Watch optionalAttributesOfTheAnswerStayInTheirCase where read := nssfMessages "optional attributes of an answer out of their case"

/-- The attributes on the selection of an AMF; and all those that an answer of another kind has no use for. -/
def amfAttributes : List String := ["targetAmfSet", "candidateAmfList", "nrfAmfSet", "nrfAmfSetNfMgtUri", "nrfAmfSetAccessTokenUri", "nrfOauth2Required", "targetAmfServiceSet"]
def selectionAttributes : List String := amfAttributes ++ ["allowedNssaiList", "configuredNssai", "rejectedNssaiInPlmn", "rejectedNssaiInTa", "nsiInformation", "targetNssai", "nsagInfos"]
/-- The attributes that another attribute of the answer makes useless. -/
def crowdedOut (j : Json) : List String :=
  (if j.has "targetNssai" then amfAttributes else []) ++ (if j.has "targetAmfSet" then ["candidateAmfList"] else []) ++ if j.has "mappingOfNssai" || j.has "snssaiInfoRspData" then selectionAttributes else []

/-- In slice information, some attributes exclude others (`crowdedOut`). With a Target NSSAI, there is nothing on the target AMFs nor on the NRF for them. The target AMF set and the list of candidate AMFs are not there together. With the mapping for a PDN connection, or with slice information for another purpose, there is no other attribute than the supported features. -/
abbrev attributesDoNotCrowdEachOther : Rule (NssfSent "attributes that exclude each other") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .should
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ crowdedOut x.json ≠ []
  demands x := ∀ n ∈ crowdedOut x.json, x.json.has n = false
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}"), ("tai", "{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetNssai\":[{\"sst\":3}]}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\",\"candidateAmfList\":[\"54804518-4191-46b3-955c-ac631f953ed9\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesDoNotCrowdEachOther.watch : Watch attributesDoNotCrowdEachOther where read := nssfMessages "attributes that exclude each other"

/-! ## The NRF for a slice -/

/-- The places of the answer that give URIs of an NRF, each with the names of its attributes for discovery, management and tokens. -/
def nrfPlaces (j : Json) : List (Json × String × String × String) :=
  (j, "nrfAmfSet", "nrfAmfSetNfMgtUri", "nrfAmfSetAccessTokenUri") :: ((objectsIn 16 j).filter (·.has "nrfId")).map fun n => (n, "nrfId", "nrfNfMgtUri", "nrfAccessTokenUri")
/-- The URI has this segment in its path. -/
def uriNames (service : String) (j : Json) : Bool := match j with | .string s => (Http.pieces '/' s.toList []).contains service | _ => false
def nrfUris (j : Json) : List (Json × String) := (nrfPlaces j).flatMap fun (o, d, m, t) => (o.values d).map (·, "nnrf-disc") ++ (o.values m).map (·, "nnrf-nfm") ++ (o.values t).map (·, "oauth2")

/-- Where slice information gives the discovery URI of an NRF, for the target AMF set or for a slice instance, it gives the URI of the NFManagement service too. -/
abbrev managementUriGoesWithTheDiscoveryUri : Rule (NssfSent "management URI of the NRF") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.7"⟩]
  strength := .should
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ ∃ p ∈ nrfPlaces x.json, p.1.has p.2.1 = true
  demands x := ∀ p ∈ nrfPlaces x.json, p.1.has p.2.1 = true → p.1.has p.2.2.1 = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf1.example.com/nnrf-disc/v1\",\"nrfNfMgtUri\":\"https://nrf1.example.com/nnrf-nfm/v1\"}}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf1.example.com/nnrf-disc/v1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managementUriGoesWithTheDiscoveryUri.watch : Watch managementUriGoesWithTheDiscoveryUri where read := nssfMessages "management URI of the NRF"

/-- The URIs of an NRF in slice information are API URIs of the service that their attribute names: `nrfAmfSet` and `nrfId` of NFDiscovery, `nrfAmfSetNfMgtUri` and `nrfNfMgtUri` of NFManagement, `nrfAmfSetAccessTokenUri` and `nrfAccessTokenUri` of AccessToken, whose URIs have "oauth2" in their path. -/
abbrev nrfUrisAreOfTheirService : Rule (NssfSent "service of the NRF URIs") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.7"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ nrfUris x.json ≠ []
  demands x := ∀ p ∈ nrfUris x.json, uriNames p.2 p.1 = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf1.example.com/nnrf-disc/v1\",\"nrfNfMgtUri\":\"https://nrf1.example.com/nnrf-nfm/v1\"}}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf1.example.com/nnrf-nfm/v1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfUrisAreOfTheirService.watch : Watch nrfUrisAreOfTheirService where read := nssfMessages "service of the NRF URIs"

/-- What the request asked to map, with the S-NSSAIs of the HPLMN for which the answer gives a mapping, or which it rejects. -/
def mappedHere {a : String} (x : NssfSent a) : List String :=
  if x.query.has "slice-info-request-for-pdn-connection" then (elementsAt x.json "mappingOfNssai").flatMap fun m => (m.values "homeSnssai").map snssaiKey
  else ((elementsAt x.json "allowedNssaiList").flatMap (elementsAt · "allowedSnssaiList")).flatMap (fun s => (s.values "mappedHomeSnssai").map snssaiKey) ++ snssaisAt x.json "rejectedNssaiInPlmn" ++ snssaisAt x.json "rejectedNssaiInTa"
def toMapHere {a : String} (x : NssfSent a) : List String := if x.query.has "slice-info-request-for-pdn-connection" then snssaisAt x.query "slice-info-request-for-pdn-connection" else if mappingAsked x then snssaisAt (registrationInfo x) "sNssaiForMapping" else []

/-- The answer to a request for a mapping gives an S-NSSAI of the VPLMN for each S-NSSAI of the HPLMN in the request: in `allowedNssaiList`, for those of `sNssaiForMapping`, unless it gives the S-NSSAI as rejected; in `mappingOfNssai`, for those of the request for a PDN connection. -/
abbrev mappingAnswersEachSlice : Rule (NssfSent "mapping in an answer") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ toMapHere x ≠ []
  demands x := ∀ s ∈ toMapHere x, (mappedHere x).any (sameText s) = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdn-connection", "[{\"sst\":2}]")]) 200 "{\"mappingOfNssai\":[{\"servingSnssai\":{\"sst\":1},\"homeSnssai\":{\"sst\":2}}]}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"sNssaiForMapping\":[{\"sst\":2},{\"sst\":3}],\"requestMapping\":true}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1},\"mappedHomeSnssai\":{\"sst\":2}}],\"accessType\":\"3GPP_ACCESS\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingAnswersEachSlice.watch : Watch mappingAnswersEachSlice where read := nssfMessages "mapping in an answer"

/-- For each S-NSSAI of the request for another purpose, the identities of slice instances that the answer gives. -/
def instancesGiven {a : String} (x : NssfSent a) : List Nat := (snssaisAt x.query "slice-info-request-for-other-purpose").map fun s =>
  ((x.json.values "snssaiInfoRspData").flatMap fun | .object l => (l.filter fun (k, _) => sameText k s).flatMap fun (_, v) => elementsAt v "nsiIds" | _ => []).length

/-- The answer to an NWDAF that asks for slice information for another purpose has, for each S-NSSAI of the request, the identities of its slice instances. -/
abbrev nwdafGetsTheInstances : Rule (NssfSent "slice instances for an NWDAF") where
  sources := [⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.15"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ x.query.has "slice-info-request-for-other-purpose" = true ∧ textAt x.query "nf-type" = some "NWDAF"
  demands x := ∀ n ∈ instancesGiven x, 0 < n
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-other-purpose", "[{\"sst\":1}]")] (sender := { nfType := "NWDAF", instanceId := "54804518-4191-46b3-955c-ac631f953edb" })) 200 "{\"snssaiInfoRspData\":{\"1\":{\"nsiIds\":[\"nsi-3\"]}}}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-other-purpose", "[{\"sst\":1}]")] (sender := { nfType := "NWDAF", instanceId := "54804518-4191-46b3-955c-ac631f953edb" })) 200 "{\"snssaiInfoRspData\":{\"1\":{}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwdafGetsTheInstances.watch : Watch nwdafGetsTheInstances where read := nssfMessages "slice instances for an NWDAF"

/-! ## Groups of slices with which a UE registers at once -/

/-- The NSSRGs of each subscribed S-NSSAI of the request. -/
def groupsOf {a : String} (x : NssfSent a) : List (String × List String) := (elementsAt (selectionInfo x) "subscribedNssai").flatMap fun s => (s.values "subscribedSnssai").map fun k => (snssaiKey k, (elementsAt s "subscribedNsSrgList").filterMap Json.string?)
/-- The lists of S-NSSAIs that a UE is to use at once: the Allowed NSSAI of each access and the Target NSSAI; an S-NSSAI by its value in the HPLMN if the answer or the request gives it. -/
def slicesTogether {a : String} (x : NssfSent a) : List (List String) :=
  let mapping := (elementsAt (selectionInfo x) "mappingOfNssai" ++ (elementsAt x.json "allowedNssaiList").flatMap (elementsAt · "allowedSnssaiList") ++ elementsAt x.json "configuredNssai").flatMap fun m =>
    ["servingSnssai", "allowedSnssai", "configuredSnssai"].flatMap fun n => (m.values n).flatMap fun s => (m.values "homeSnssai" ++ m.values "mappedHomeSnssai").map fun h => (snssaiKey s, snssaiKey h)
  let home (s : String) : String := ((mapping.find? (·.1 == s)).map (·.2)).getD s
  ((elementsAt x.json "allowedNssaiList").map fun l => (elementsAt l "allowedSnssaiList").flatMap fun s => (s.values "allowedSnssai").map fun k => home (snssaiKey k)) ++ if x.json.has "targetNssai" then [(snssaisAt x.json "targetNssai").map home] else []
/-- One group has all those that the request gives as subscribed. -/
def shareAGroup (groups : List (String × List String)) (slices : List String) : Bool := match slices.filter fun s => groups.any (·.1 == s) with
  | [] => true
  | s :: r => ((groups.filter (·.1 == s)).flatMap (·.2)).any fun g => r.all fun t => groups.any fun (u, l) => u == t && l.contains g

/-- If the request gives the NSSRGs of the subscribed S-NSSAIs, the S-NSSAIs of the Allowed NSSAI of an access, and those of the Target NSSAI, have one NSSRG in common. An S-NSSAI of the serving PLMN counts as the one of the HPLMN to which it maps; one that the request does not give as subscribed is not judged. -/
abbrev allowedSlicesShareAGroup : Rule (NssfSent "groups of the slices allowed") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.4"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ selectionAsked x = true ∧ (groupsOf x).any (!·.2.isEmpty) = true ∧ slicesTogether x ≠ []
  demands x := ∀ l ∈ slicesTogether x, shareAGroup (groupsOf x) l = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1},{\"sst\":2}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1},\"subscribedNsSrgList\":[\"a\"]},{\"subscribedSnssai\":{\"sst\":2},\"subscribedNsSrgList\":[\"b\"]}]}"), ("tai", "{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetNssai\":[{\"sst\":2}]}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1},{\"sst\":2}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1},\"subscribedNsSrgList\":[\"a\"]},{\"subscribedSnssai\":{\"sst\":2},\"subscribedNsSrgList\":[\"b\"]}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}},{\"allowedSnssai\":{\"sst\":2}}],\"accessType\":\"3GPP_ACCESS\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedSlicesShareAGroup.watch : Watch allowedSlicesShareAGroup where read := nssfMessages "groups of the slices allowed"

/-- An S-NSSAI that the NSSF allows beyond the ordinary content: the UE subscribes to it and did not request it, and it is not one of the defaults that replace a Requested NSSAI of which nothing is allowed. The subscription is compared with the S-NSSAI of the HPLMN if the element has one. -/
def isExtraSlice (subscribed : List Json) (requested : List String) (allowed : List Json) (s : Json) : Bool :=
  let own (e : Json) : List String := (e.values "allowedSnssai").map snssaiKey
  let mapped := s.values "mappedHomeSnssai"; let home := if mapped.isEmpty then own s else mapped.map snssaiKey
  subscribed.any fun e => (e.values "subscribedSnssai").any (fun k => home.contains (snssaiKey k)) && !(own s).any requested.contains && (!isTrue e "defaultIndication" || allowed.any fun o => (own o).any requested.contains)

/-- By its local policy, the NSSF may put in the Allowed NSSAI a subscribed S-NSSAI beyond the ordinary content (`isExtraSlice`): one that was not requested, marked as default or not. A requested and subscribed S-NSSAI, or the defaults when nothing requested is allowed, are the ordinary content. -/
abbrev allowedNssaiMayHaveOtherSlices : Rule (NssfSent "other slices in the Allowed NSSAI") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .may
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ selectionAsked x = true ∧ (allowedLists x) ≠ [] ∧ (elementsAt (selectionInfo x) "subscribedNssai").isEmpty = false
  demands x := (allowedLists x).any (fun l => l.items.any (isExtraSlice (elementsAt (selectionInfo x) "subscribedNssai") (snssaisAt (selectionInfo x) "requestedNssai") l.items)) = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}},{\"subscribedSnssai\":{\"sst\":2}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}},{\"allowedSnssai\":{\"sst\":2}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\"}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}},{\"subscribedSnssai\":{\"sst\":2}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedNssaiMayHaveOtherSlices.watch : Watch allowedNssaiMayHaveOtherSlices where read := nssfMessages "other slices in the Allowed NSSAI"

/-! ## What the attributes say -/

/-- The attributes of the answer with slices, AMFs and services of the NRF: the texts that each has, if it is there, and what the NSSF decided (the things of `FiveG/Nssf/Events.lean`). -/
def sliceAnswerTexts {a : String} (x : NssfSent a) : List (Option (List String) × String) :=
  let j := x.json; let list (n : String) (l : List String) : Option (List String) := if j.has n then some l else none
  let allowed (access : String) : Option (List String) := match (elementsAt j "allowedNssaiList").filter fun l => textAt l "accessType" == some access with
    | [] => none
    | ls => some ((ls.flatMap (elementsAt · "allowedSnssaiList")).flatMap fun s => (s.values "allowedSnssai").map snssaiKey)
  let services (b : Bool) : List String := (objectsIn 16 j).flatMap (oauthServices b)
  [(if mappingAsked x then none else allowed "3GPP_ACCESS", "S-NSSAI allowed over 3GPP_ACCESS"), (if mappingAsked x then none else allowed "NON_3GPP_ACCESS", "S-NSSAI allowed over NON_3GPP_ACCESS"),
    (list "configuredNssai" ((elementsAt j "configuredNssai").flatMap fun s => (s.values "configuredSnssai").map snssaiKey), "configured S-NSSAI"),
    (list "rejectedNssaiInPlmn" (snssaisAt j "rejectedNssaiInPlmn"), "S-NSSAI rejected in the PLMN"), (list "rejectedNssaiInTa" (snssaisAt j "rejectedNssaiInTa"), "S-NSSAI rejected in the TA"), (list "targetNssai" (snssaisAt j "targetNssai"), "target S-NSSAI"),
    (list "candidateAmfList" ((elementsAt j "candidateAmfList").filterMap Json.string?), "candidate AMF"), (list "targetAmfSet" (textAt j "targetAmfSet").toList, "target AMF set"), (list "targetAmfServiceSet" (textAt j "targetAmfServiceSet").toList, "target AMF service set"),
    (if (services true).isEmpty then none else some (services true), "NRF service that requires OAuth 2.0"), (if (services false).isEmpty then none else some (services false), "NRF service that does not require OAuth 2.0")]

/-- The slice information in an answer is what the NSSF decided (`sliceAnswerTexts`), all of it and nothing else: the S-NSSAIs allowed over each access, the configured ones, those rejected in the PLMN and in the tracking area, the Target NSSAI, the target AMF set with its MCC, MNC, region and set, the candidate AMFs, the target AMF service set, and, true or false, which services of the NRF require OAuth 2.0. -/
abbrev sliceInformationIsTrue : Rule (NssfSent "truth of slice information") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.5"⟩, ⟨"29.531", "6.1.6.2.6"⟩, ⟨"29.531", "6.1.6.2.7"⟩, ⟨"29.531", "6.1.6.2.12"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ comparable x (sliceAnswerTexts x) ≠ []
  demands x := ∀ p ∈ comparable x (sliceAnswerTexts x), sameSet p.1 p.2 = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\"}" (facts := [.known "S-NSSAI allowed over 3GPP_ACCESS" "1", .known "target AMF set" "123-45-0A-001"]) }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"rejectedNssaiInPlmn\":[{\"sst\":2}]}" (facts := [.known "S-NSSAI rejected in the PLMN" "2", .known "S-NSSAI rejected in the PLMN" "3"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceInformationIsTrue.watch : Watch sliceInformationIsTrue where read := nssfMessages "truth of slice information"

/-- Every pair in a message of an S-NSSAI of the serving network and one of the home network, written as in the facts. -/
def mappingsIn {a : String} (x : NssfSent a) : List String := (objectsIn 16 (if x.isRequest then x.query else x.json)).flatMap fun o =>
  [("servingSnssai", "homeSnssai"), ("allowedSnssai", "mappedHomeSnssai"), ("configuredSnssai", "mappedHomeSnssai")].flatMap fun (s, h) => (o.values s).flatMap fun v => (o.values h).map fun w => snssaiKey v ++ " = " ++ snssaiKey w

/-- Where a message gives an S-NSSAI of the serving network with one of the home network, in a mapping, an allowed or a configured S-NSSAI, the second is the one to which the first maps. -/
abbrev mappingsAreTrue : Rule (NssfSent "truth of the mappings") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.5"⟩, ⟨"29.531", "6.1.6.2.8"⟩, ⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.12"⟩,
    ⟨"29.531", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.opIn [.getSliceInformation] = true ∧ mappingsIn x ≠ [] ∧ x.known "slice mapping" ≠ []
  demands x := ∀ m ∈ mappingsIn x, (x.known "slice mapping").any (sameText m) = true
  respected := { sent := sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"mappingOfNssai\":[{\"servingSnssai\":{\"sst\":1},\"homeSnssai\":{\"sst\":2}}]}")] [.known "slice mapping" "1 = 2"] }
  broken := { sent := sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"mappingOfNssai\":[{\"servingSnssai\":{\"sst\":1},\"homeSnssai\":{\"sst\":2}}]}")] [.known "slice mapping" "1 = 3"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingsAreTrue.watch : Watch mappingsAreTrue where read := nssfMessages "truth of the mappings"

/-- The NSSF of the serving PLMN that asked the one of the home PLMN about a PDU session gives its consumer the information on the slice instance that it received. -/
abbrev homeInstanceIsPassedOn : Rule (NssfSent "slice instance of the home PLMN") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ x.query.has "slice-info-request-for-pdu-session" = true ∧ (x.relays.any fun t => t.response.any fun r => r.json.has "nsiInformation") = true
  demands x := ∀ t ∈ x.relays, ∀ r ∈ t.response, (r.json.values "nsiInformation").all (fun n => (x.json.values "nsiInformation").any (Json.same n)) = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"HOME_ROUTED_ROAMING\",\"homeSnssai\":{\"sst\":2}}")]) 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf.example.org/nnrf-disc/v1\",\"nrfNfMgtUri\":\"https://nrf.example.org/nnrf-nfm/v1\"}}", relays := some ⟨nssfRequest .getSliceInformation (query := some (nssfQuery [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":2},\"roamingIndication\":\"HOME_ROUTED_ROAMING\"}")] anNssf)) (sender := anNssf) (to := homeNssf), some (nssfResponse 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf.example.org/nnrf-disc/v1\",\"nrfNfMgtUri\":\"https://nrf.example.org/nnrf-nfm/v1\"}}")⟩ }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"HOME_ROUTED_ROAMING\",\"homeSnssai\":{\"sst\":2}}")]) 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf1.example.com/nnrf-disc/v1\"}}", relays := some ⟨nssfRequest .getSliceInformation (query := some (nssfQuery [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":2},\"roamingIndication\":\"HOME_ROUTED_ROAMING\"}")] anNssf)) (sender := anNssf) (to := homeNssf), some (nssfResponse 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf.example.org/nnrf-disc/v1\",\"nrfNfMgtUri\":\"https://nrf.example.org/nnrf-nfm/v1\"}}")⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeInstanceIsPassedOn.watch : Watch homeInstanceIsPassedOn where read := nssfMessages "slice instance of the home PLMN"

/-- The answer 200 to a request for slice information has NSAG information only if the request said that the UE supports NSAG. -/
abbrev nsagOnlyForUesThatSupportIt : Rule (NssfSent "NSAG information without support of the UE") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ isTrue (selectionInfo x) "nsagSupported" = false
  demands x := x.json.has "nsagInfos" = false
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\"}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}],\"nsagSupported\":false}")]) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-001\",\"nsagInfos\":[{\"nsagIds\":[1],\"snssaiList\":[{\"sst\":1}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsagOnlyForUesThatSupportIt.watch : Watch nsagOnlyForUesThatSupportIt where read := nssfMessages "NSAG information without support of the UE"

end FiveG.Nssf
