import FiveG.Nrf.NfmApi

/-! The Nnrf_AccessToken API (29.510 6.3): the parameters of a token request, the token and its claims, the errors, and the retrieval of keys with multipart messages.
What clause 5 already asks of the same messages stays in `Requests.lean` and `Answers.lean`, whose rules name the clauses of 6.3 that ask the same. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## The token request -/

/-- The values of a parameter of the form of the token request, percent-decoded; for an answer, those of the request that it answers. -/
def formValues {a : String} (x : NrfSent a) (name : String) : List String := ((formOf x.request.body).filter (·.1 == name)).map (·.2)
def formHas {a : String} (x : NrfSent a) (name : String) : Bool := !(formValues x name).isEmpty
/-- The network of a consumer or a producer is a PLMN, without NID; `false` when it is not known. -/
def isPlmn (network : String) : Bool := network != "" && (networkParts network).2.2.isNone
def isSnpn (network : String) : Bool := (networkParts network).2.2.isSome
/-- The networks where the producer is known to be, other than that of the consumer. -/
def otherTargets {a : String} (x : NrfSent a) : List String := (x.known "target network").filter (· != x.sent.sender.network)

/-- The conditional parameters that this token request has to have. nfType and targetNfType: a token for an NF type. targetNfInstanceId: a token for a given producer whose instance is known. requesterPlmn: a consumer in a PLMN asks for a producer of another PLMN. targetPlmn: a consumer asks for a producer of another PLMN; targetSnpn: of another SNPN. hnrfAccessTokenUri: an hSMF in home routed roaming, with the URI from the home NSSF. sourceNfInstanceId: a DCCF for a source NF, or an MTLF for another ML model consumer, when the instance is known. vendorId: an NWDAF for MTLF or AnLF services. analyticsIds: the same, or a VFL server. requesterInterIndList: an MTLF that supports interoperability, or a VFL server. sourceVendorId: an MTLF for another ML model consumer, when the vendor is known. afId: a VFL server towards an external AF, or a NEF for one. -/
def neededTokenParameters {a : String} (x : NrfSent a) : List String :=
  (if x.is .tokenForNfType then ["nfType", "targetNfType"] else []) ++
  (if x.isNot .tokenForNfType && x.known "target instance" != [] then ["targetNfInstanceId"] else []) ++
  (if isPlmn x.sent.sender.network && (otherTargets x).any isPlmn then ["requesterPlmn"] else []) ++
  (if (otherTargets x).any isPlmn then ["targetPlmn"] else []) ++ (if (otherTargets x).any isSnpn then ["targetSnpn"] else []) ++
  (if x.is .homeRoutedHsmf then ["hnrfAccessTokenUri"] else []) ++
  (if (x.is .dccfForSource || x.is .mtlfForMlConsumer) && x.known "source NF instance" != [] then ["sourceNfInstanceId"] else []) ++
  (if x.is .forMlServices then ["vendorId"] else []) ++ (if x.is .forMlServices || x.is .vflServer then ["analyticsIds"] else []) ++
  (if x.is .mtlfInteroperable || x.is .vflServer then ["requesterInterIndList"] else []) ++
  (if x.is .mtlfForMlConsumer && x.known "vendor of the ML model consumer" != [] then ["sourceVendorId"] else []) ++
  (if x.is .vflTowardsExternalAf then ["afId"] else [])

/-- A consumer that asks for a token gives each conditional parameter whose case is there (`neededTokenParameters`). -/
abbrev conditionalTokenParametersAreGiven : Rule (NrfSent "conditional parameters of a token request") where
  sources := [⟨"29.510", "6.3.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true ∧ neededTokenParameters x ≠ []
  demands x := ∀ p ∈ neededTokenParameters x, formHas x p = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm", told := [(.tokenForNfType, true)] }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm", told := [(.tokenForNfType, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalTokenParametersAreGiven.watch : Watch conditionalTokenParametersAreGiven where read := nrfMessages "conditional parameters of a token request"

/-- The value is a JSON text that names this network: MCC and MNC, and NID for an SNPN. -/
def textNamesNetwork (v : String) (network : String) : Bool := (Json.read (ascii v)).any (namesNetwork · network)
/-- The value is a JSON array, or one element, each of which is one of these JSON texts. -/
def elementsAmong (v : String) (allowed : List String) : Bool := match Json.read (ascii v) with
  | some (.array l) => l.all fun e => allowed.any fun t => (Json.read (ascii t)).any (Json.same e)
  | some e => allowed.any fun t => (Json.read (ascii t)).any (Json.same e)
  | none => false
/-- The PLMN of a network, without its NID. -/
def plmnOf (network : String) : String := match networkParts network with | (mcc, mnc, _) => mcc ++ "-" ++ mnc

/-- What the parameters of this token request say is true. nfInstanceId: the instance of the consumer; nfType: its type. targetNfType: the type of the producer; targetNfInstanceId: its instance. requesterPlmn: the network on whose behalf the requests will go, or else that of the consumer. targetPlmn: the PLMN of the producer; targetSnpn: its SNPN. hnrfAccessTokenUri: the URI received from the home NSSF. sourceNfInstanceId: the source NF or the ML model consumer. requesterSnssaiList, towards another network: S-NSSAIs of the target PLMN. -/
def tokenValuesTrue {a : String} (x : NrfSent a) : Bool :=
  let me := x.sent.sender; let o := x.known "target network"
  (me.instanceId == "" || (formValues x "nfInstanceId").all (sameText · me.instanceId)) && (me.nfType == "" || (formValues x "nfType").all (· == me.nfType)) &&
  (x.known "NF type of the producer" == [] || (formValues x "targetNfType").all (x.known "NF type of the producer").contains) &&
  (x.known "target instance" == [] || (formValues x "targetNfInstanceId").all fun v => (x.known "target instance").any (sameText v)) &&
  (formValues x "requesterPlmn").all (fun v => match x.known "network on whose behalf" with | [] => me.network == "" || textNamesNetwork v (plmnOf me.network) | l => l.any (textNamesNetwork v ·)) &&
  (o == [] || (formValues x "targetPlmn").all fun v => o.any fun n => textNamesNetwork v (plmnOf n)) && (o == [] || (formValues x "targetSnpn").all fun v => o.any (textNamesNetwork v ·)) &&
  (x.known "access token URI of the home NRF" == [] || (formValues x "hnrfAccessTokenUri").all (x.known "access token URI of the home NRF").contains) &&
  (x.known "source NF instance" == [] || (formValues x "sourceNfInstanceId").all fun v => (x.known "source NF instance").any (sameText v)) &&
  (otherTargets x == [] || x.known "S-NSSAI of the target PLMN" == [] || (formValues x "requesterSnssaiList").all (elementsAmong · (x.known "S-NSSAI of the target PLMN")))

/-- The parameters of a token request say what is true (`tokenValuesTrue`): the instance and the type of the consumer, the type and the instance of the producer, the PLMN on whose behalf the consumer asks, the PLMN or SNPN of the producer, the token URI of the home NRF, the source NF, and, towards another PLMN, S-NSSAIs of the target PLMN for those of the requester. -/
abbrev tokenParametersAreTrue : Rule (NrfSent "values of a token request") where
  sources := [⟨"29.510", "6.3.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true ∧ x.sent.originates = true
  demands x := tokenValuesTrue x = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm&targetPlmn=%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D&requesterPlmn=%7B%22mcc%22%3A%22123%22%2C%22mnc%22%3A%2245%22%7D" (facts := [.known "target network" "999-01"]) }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=SMF&targetNfType=UDM&scope=nudm-sdm" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenParametersAreTrue.watch : Watch tokenParametersAreTrue where read := nrfMessages "values of a token request"

/-- The optional parameters that this request may have: requesterPlmn in the same PLMN too, requesterSnssaiList, requesterFqdn, requesterSnpnList; targetSnssaiList, targetNsiList and targetNfSetId for an NF type; targetNfServiceSetId for a given instance; vendorId for a VFL server. -/
def optionalTokenParameters {a : String} (x : NrfSent a) : List String :=
  ["requesterPlmn", "requesterSnssaiList", "requesterFqdn", "requesterSnpnList"] ++ (if x.is .tokenForNfType then ["targetSnssaiList", "targetNsiList", "targetNfSetId"] else []) ++
  (if x.isNot .tokenForNfType then ["targetNfServiceSetId"] else []) ++ (if x.is .vflServer then ["vendorId"] else [])

/-- A token request may have the optional parameters of its case (`optionalTokenParameters`). -/
abbrev optionalTokenParametersMayBeGiven : Rule (NrfSent "optional parameters of a token request") where
  sources := [⟨"29.510", "6.3.5.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true
  demands x := ∃ p ∈ optionalTokenParameters x, formHas x p = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm&targetNsiList=Slice+A", told := [(.tokenForNfType, true)] }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm", told := [(.tokenForNfType, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalTokenParametersMayBeGiven.watch : Watch optionalTokenParametersMayBeGiven where read := nrfMessages "optional parameters of a token request"

/-- The parameters that this request does not have, its case being another: those of an NF type in a request for a given instance, targetNfServiceSetId in a request for an NF type; requesterPlmnList, which requesterPlmn replaces. -/
def excludedTokenParameters {a : String} (x : NrfSent a) : List String :=
  (if x.isNot .tokenForNfType then ["targetSnssaiList", "targetNsiList", "targetNfSetId"] else []) ++ (if x.is .tokenForNfType then ["targetNfServiceSetId"] else []) ++ ["requesterPlmnList"]

/-- A token request for a given instance has no targetSnssaiList, targetNsiList nor targetNfSetId, which the text allows for an NF type only; one for an NF type has no targetNfServiceSetId, allowed for a given instance only. No request has requesterPlmnList, deprecated in favour of requesterPlmn. -/
abbrev tokenParametersStayInTheirCase : Rule (NrfSent "parameters out of their case") where
  sources := [⟨"29.510", "6.3.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true
  demands x := ∀ p ∈ excludedTokenParameters x, formHas x p = false
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm&targetNfInstanceId=4947a69a-f61b-4bc1-b9da-47c9c5d14b70", told := [(.tokenForNfType, false)] }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm&targetNfInstanceId=4947a69a-f61b-4bc1-b9da-47c9c5d14b70&targetNfSetId=set1", told := [(.tokenForNfType, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenParametersStayInTheirCase.watch : Watch tokenParametersStayInTheirCase where read := nrfMessages "parameters out of their case"

/-- The parameters of a token request that come at most once. -/
def singleTokenParameters : List String := ["grant_type", "nfInstanceId", "nfType", "targetNfType", "scope", "targetNfInstanceId", "requesterPlmn", "requesterFqdn", "targetPlmn", "targetSnpn", "targetNfSetId",
  "targetNfServiceSetId", "hnrfAccessTokenUri", "sourceNfInstanceId", "vendorId", "sourceVendorId", "afId"]
/-- The array parameters of a token request, with the least number of elements. -/
def arrayTokenParameters : List (String × Nat) := [("requesterPlmnList", 2), ("requesterSnssaiList", 1), ("requesterSnpnList", 1), ("targetSnssaiList", 1), ("targetNsiList", 1), ("analyticsIds", 1), ("requesterInterIndList", 1)]
/-- How many elements a parameter has: those of each JSON array, one for each other value. -/
def elementCount (values : List String) : Nat := values.foldl (fun n v => n + match Json.read (ascii v) with | some (.array l) => l.length | _ => 1) 0
/-- An interoperability indicator has its Analytics ID and a list of one vendor or more. -/
def isInterInd (j : Json) : Bool := j.has "analyticsId" && !(elementsAt j "vendorList").isEmpty
/-- The interoperability indicators of a value. -/
def interIndsIn (v : String) : List Json := match Json.read (ascii v) with | some (.array l) => l | some e => [e] | none => []

/-- In a token request, the parameters of one value come at most once, and an array that is given has at least its least number of elements: two PLMNs in requesterPlmnList, one element in the other arrays. Each interoperability indicator has its Analytics ID and one vendor or more. -/
abbrev tokenParametersHaveTheirCardinality : Rule (NrfSent "cardinality of a token request") where
  sources := [⟨"29.510", "6.3.5.2.2"⟩, ⟨"29.510", "6.3.5.2.6"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true
  demands x := (∀ p ∈ singleTokenParameters, (formValues x p).length ≤ 1) ∧ (∀ p ∈ arrayTokenParameters, formHas x p.1 = true → p.2 ≤ elementCount (formValues x p.1)) ∧
    ∀ v ∈ formValues x "requesterInterIndList", (interIndsIn v).all isInterInd = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm&targetNsiList=Slice+A&targetNsiList=Slice+B" }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm&scope=nudm-uecm" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenParametersHaveTheirCardinality.watch : Watch tokenParametersHaveTheirCardinality where read := nrfMessages "cardinality of a token request"

/-- With subscription-based routing to a target core network, the token request has targetPlmn with the PLMN of the producer. -/
abbrev routedRequestNamesTheProducerPlmn : Rule (NrfSent "target PLMN with subscription-based routing") where
  sources := [⟨"29.510", "6.3.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true ∧ x.is .subscriptionBasedRouting = true ∧ x.known "target network" ≠ []
  demands x := ∃ v ∈ formValues x "targetPlmn", (x.known "target network").any (fun n => textNamesNetwork v (plmnOf n)) = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm&targetPlmn=%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D&requesterPlmn=%7B%22mcc%22%3A%22123%22%2C%22mnc%22%3A%2245%22%7D" (facts := [.known "target network" "999-01"]), told := [(.subscriptionBasedRouting, true)] }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm" (facts := [.known "target network" "999-01"]), told := [(.subscriptionBasedRouting, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routedRequestNamesTheProducerPlmn.watch : Watch routedRequestNamesTheProducerPlmn where read := nrfMessages "target PLMN with subscription-based routing"

/-- With subscription-based routing, a token request for a producer of another PLMN goes directly to that PLMN, not through another one such as the HPLMN. -/
abbrev routedTokenRequestGoesStraight : Rule (NrfDecided .routesTokenRequestDirectly) where
  sources := [⟨"29.510", "6.3.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .subscriptionBasedRouting = true ∧ x.is .targetInOtherNetwork = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.subscriptionBasedRouting, true), (.targetInOtherNetwork, true)], done := true }
  broken := { nfType := "AMF", told := [(.subscriptionBasedRouting, true), (.targetInOtherNetwork, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routedTokenRequestGoesStraight.watch : Watch routedTokenRequestGoesStraight where read := nrfDecided .routesTokenRequestDirectly

/-! ## Scopes -/

/-- A scope text as the pattern of the APIs writes it: words of letters, digits, `_`, `:` and `-`, separated by one space. -/
def isScopeText (s : String) : Bool :=
  let ok (c : Char) := c.isAlphanum || c == '_' || c == ':' || c == '-'
  let words := Http.pieces ' ' s.toList []
  !words.isEmpty && words.all fun w => !w.toList.isEmpty && w.toList.all ok
example : isScopeText "nudm-sdm nnrf-nfm:nf-instances:read" = true ∧ isScopeText "nudm-sdm  nudm-uecm" = false ∧ isScopeText "" = false := by decide +kernel
/-- The claims of the token in an answer. -/
def claimsOf {a : String} (x : NrfSent a) : Json := match textAt x.json "access_token" with | some t => tokenRow t 1 | none => .null
/-- The scope texts of a message of the token endpoint: that of the request, with spaces written as plus signs where the form was not decoded; that of the answer; that of the claims of the token. -/
def scopeTexts {a : String} (x : NrfSent a) : List String :=
  if x.isRequest then (formValues x "scope").map fun v => String.ofList (v.toList.map fun c => if c = '+' then ' ' else c)
  else ((textAt x.json "scope").toList ++ (textAt (claimsOf x) "scope").toList)

/-- The scopes of a token request, of the answer and of the claims of the token are words of letters, digits, `_`, `:` and `-`, separated by single spaces. -/
abbrev scopesHaveTheirForm : Rule (NrfSent "form of scopes") where
  sources := [⟨"29.510", "6.3.5.2.2"⟩, ⟨"29.510", "6.3.5.2.3"⟩, ⟨"29.510", "6.3.5.2.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NRF"]
  applies x := x.opIn [.getToken] = true ∧ scopeTexts x ≠ []
  demands x := ∀ s ∈ scopeTexts x, isScopeText s = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm+nudm-uecm" }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtICBudWRtLXVlY20iLCJleHAiOjE3NjcyMjU2MDB9.c2ln\",\"token_type\":\"Bearer\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopesHaveTheirForm.watch : Watch scopesHaveTheirForm where read := nrfMessages "form of scopes"

/-- When the scope granted is the one asked for, the answer may leave the scope out. -/
abbrev sameScopeMayBeLeftOut : Rule (NrfSent "scope as asked") where
  sources := [⟨"29.510", "6.3.5.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.known "scope granted" ≠ [] ∧ (scopeAsked x).any (x.known "scope granted").contains = true
  demands x := x.json.has "scope" = false
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}" (facts := [.known "scope granted" "nudm-sdm"]) (request := nrfRequest .getToken "grant_type=client_credentials&scope=nudm-sdm") }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\",\"scope\":\"nudm-sdm\"}" (facts := [.known "scope granted" "nudm-sdm"]) (request := nrfRequest .getToken "grant_type=client_credentials&scope=nudm-sdm") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameScopeMayBeLeftOut.watch : Watch sameScopeMayBeLeftOut where read := nrfMessages "scope as asked"

/-! ## Answers to a token request -/

/-- The answer of the NRF that tells the error of a token request, an AccessTokenErr in JSON, not cached. -/
def tokenError (status : Nat) (body : String) (headers : List (String × String) := [("cache-control", "no-store"), ("pragma", "no-cache")]) : SbiSent :=
  { sender := anNrf, next := some aConsumer, request := nrfRequest .getToken (to := anNrf),
    response := some { status := status, headers := ("content-type", "application/json") :: headers, body := ascii body } }

/-- The answers 200 and 400 of the NRF to a token request have Cache-Control "no-store" and Pragma "no-cache". -/
abbrev tokenAnswersAreNotCached : Rule (NrfSent "caching of a token answer") where
  sources := [⟨"29.510", "6.3.4.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.byNrf = true ∧ (x.status = 200 ∨ x.status = 400)
  demands x := x.header "cache-control" = some "no-store" ∧ x.header "pragma" = some "no-cache"
  respected := { sent := tokenError 400 "{\"error\":\"invalid_scope\"}" }
  broken := { sent := tokenError 400 "{\"error\":\"invalid_scope\"}" [("cache-control", "max-age=60")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenAnswersAreNotCached.watch : Watch tokenAnswersAreNotCached where read := nrfMessages "caching of a token answer"

/-- The answer that tells the error of a token request may describe it in `error_description`, and give in `error_uri` a page about it. -/
abbrev tokenErrorMayBeExplained : Rule (NrfSent "explanation of a token error") where
  sources := [⟨"29.510", "6.3.5.2.5"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ (x.status = 400 ∨ x.status = 401) ∧ x.json.has "error" = true
  demands x := x.json.has "error_description" = true ∨ x.json.has "error_uri" = true
  respected := { sent := tokenError 400 "{\"error\":\"invalid_scope\",\"error_description\":\"unknown service\"}" }
  broken := { sent := tokenError 400 "{\"error\":\"invalid_scope\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenErrorMayBeExplained.watch : Watch tokenErrorMayBeExplained where read := nrfMessages "explanation of a token error"

/-- A 400 with ProblemDetails to a token request comes only from an SCP or a SEPP, for an error that it originates. -/
abbrev relaysGiveProblemDetailsForTheirErrors : Rule (NrfSent "problem details of a token request") where
  sources := [⟨"29.510", "6.3.4.2.2"⟩]
  strength := .must
  actors := ["NRF", "SCP", "SEPP"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 400 ∧ x.hasProblemDetails = true
  demands x := (x.sent.sender.kind = .scp ∨ x.sent.sender.kind = .sepp) ∧ x.sent.originates = true
  respected := { sent := nrfReply .getToken 400 "{\"status\":400,\"cause\":\"MSG_LOOP_DETECTED\"}" (sender := nrfScp) }
  broken := { sent := nrfReply .getToken 400 "{\"status\":400,\"cause\":\"MANDATORY_IE_MISSING\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysGiveProblemDetailsForTheirErrors.watch : Watch relaysGiveProblemDetailsForTheirErrors where read := nrfMessages "problem details of a token request"

/-- The names of the parameters that the ProblemDetails calls invalid. -/
def invalidParamNames (j : Json) : List String := (elementsAt j "invalidParams").filterMap (textAt · "param")

/-- The answer 403 of the NRF to a token request has ProblemDetails with the cause MISSING_PARAMETER, and `invalidParams` names the information of the requester that is missing. -/
abbrev refusedTokenNamesWhatIsMissing : Rule (NrfSent "refusal of a token") where
  sources := [⟨"29.510", "6.3.4.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.byNrf = true ∧ x.status = 403
  demands x := x.hasProblemDetails = true ∧ textAt x.json "cause" = some "MISSING_PARAMETER" ∧ invalidParamNames x.json ≠ [] ∧ ∀ p ∈ x.known "missing parameter", p ∈ invalidParamNames x.json
  respected := { sent := nrfReply .getToken 403 "{\"cause\":\"MISSING_PARAMETER\",\"invalidParams\":[{\"param\":\"requesterSnssaiList\"}]}" [] [.known "missing parameter" "requesterSnssaiList"] }
  broken := { sent := nrfReply .getToken 403 "{\"cause\":\"MISSING_PARAMETER\"}" [] [.known "missing parameter" "requesterSnssaiList"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedTokenNamesWhatIsMissing.watch : Watch refusedTokenNamesWhatIsMissing where read := nrfMessages "refusal of a token"

/-- A requester that may not ask for a token for the NF concerned gets 403 from the NRF. -/
abbrev unallowedRequesterGets403 : Rule (NrfSent "requester not allowed") where
  sources := [⟨"29.510", "6.3.4.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.byNrf = true ∧ x.isNot .requesterAllowedByProfile = true
  demands x := x.status = 403
  respected := { sent := nrfReply .getToken 403 "{\"cause\":\"MISSING_PARAMETER\",\"invalidParams\":[{\"param\":\"requesterSnssaiList\"}]}", told := [(.requesterAllowedByProfile, false)] }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}", told := [(.requesterAllowedByProfile, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unallowedRequesterGets403.watch : Watch unallowedRequesterGets403 where read := nrfMessages "requester not allowed"

/-- A token request from a requester that the authorization parameters of the target profile do not allow is rejected. -/
abbrev unallowedRequesterShouldBeRefused : Rule (NrfSent "requester outside the authorization parameters") where
  sources := [⟨"29.510", "6.3.5.2.2"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.byNrf = true ∧ x.isNot .requesterAllowedByProfile = true
  demands x := 400 ≤ x.status
  respected := { sent := nrfReply .getToken 403 "{\"cause\":\"MISSING_PARAMETER\",\"invalidParams\":[{\"param\":\"requesterSnssaiList\"}]}", told := [(.requesterAllowedByProfile, false)] }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}", told := [(.requesterAllowedByProfile, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unallowedRequesterShouldBeRefused.watch : Watch unallowedRequesterShouldBeRefused where read := nrfMessages "requester outside the authorization parameters"

/-! ## Claims of a token -/

/-- The audience is a list of NF instance IDs. -/
def audienceIds (j : Json) : List String := match j.values "aud" with | [.array l] => l.filterMap Json.string? | _ => []
def audienceType (j : Json) : Option String := match j.values "aud" with | [.string s] => some s | _ => none
/-- What the claims of this token say is true. iss: the NRF; sub: the consumer of the request; aud: the producer instances, among them the one that the request named, or else the NF type of the request; exp: an integer; producerNfServiceSetId: the one of the request; producerSnpnId: the SNPN of the producer. -/
def claimsTrue {a : String} (x : NrfSent a) : Bool :=
  let c := claimsOf x
  (x.sent.sender.instanceId == "" || (textAt c "iss").any (sameText · x.sent.sender.instanceId)) && (formValues x "nfInstanceId").all (fun i => (textAt c "sub").any (sameText · i)) &&
  (match formValues x "targetNfInstanceId" with
    | [] => (audienceIds c != [] && (audienceIds c).all uuid.accepts) || (audienceType c).any fun t => (formValues x "targetNfType").all (· == t)
    | l => l.all fun i => (audienceIds c).any (sameText · i)) &&
  c.one "exp" Json.isInteger && (textAt c "producerNfServiceSetId").all (fun v => formValues x "targetNfServiceSetId" == [v]) &&
  (c.values "producerSnpnId").all fun v => (x.known "network of the producer").any (namesNetwork v)

/-- The claims of the token say what is true (`claimsTrue`): the NF instance of the NRF as issuer, that of the consumer as subject, as audience the producer instances, which include the one asked for, or the NF type asked for, the expiration time as an integer; and, when they are there, the NF service set asked for and the SNPN of the producer. -/
abbrev claimsAreTrue : Rule (NrfSent "claims of a token") where
  sources := [⟨"29.510", "6.3.5.2.4"⟩, ⟨"29.510", "6.3.5.4.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.byNrf = true ∧ x.json.has "access_token" = true
  demands x := claimsTrue x = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwfQ.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDkiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwfQ.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def claimsAreTrue.watch : Watch claimsAreTrue where read := nrfMessages "claims of a token"

/-- The NRF provides this claim. -/
def provides {a : String} (x : NrfSent a) (claim : String) : Bool := (x.known "claim that the NRF provides").contains claim
/-- The conditional claims that this token has to have. consumerPlmnId, consumerSnpnId: the NRF provides them. producerPlmnId: it provides it and the producer belongs to a PLMN; producerSnpnId: to an SNPN. sourceNfInstanceId: it provides it, for a DCCF on behalf of a source NF or an MTLF on behalf of another ML model consumer. analyticsIdList: an NWDAF for MTLF or AnLF services, or a VFL server. afId: a VFL server towards an external AF, or a NEF for one. -/
def neededClaims {a : String} (x : NrfSent a) : List String :=
  let p := x.known "network of the producer"
  ["consumerPlmnId", "consumerSnpnId"].filter (provides x) ++ (if provides x "producerPlmnId" && p.any isPlmn then ["producerPlmnId"] else []) ++
  (if provides x "producerSnpnId" && p.any isSnpn then ["producerSnpnId"] else []) ++
  (if provides x "sourceNfInstanceId" && (x.is .dccfForSource || x.is .mtlfForMlConsumer) then ["sourceNfInstanceId"] else []) ++
  (if x.is .forMlServices || x.is .vflServer then ["analyticsIdList"] else []) ++ (if x.is .vflTowardsExternalAf then ["afId"] else [])

/-- The token has each conditional claim whose case is there (`neededClaims`). -/
abbrev conditionalClaimsAreGiven : Rule (NrfSent "conditional claims") where
  sources := [⟨"29.510", "6.3.5.2.4"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.byNrf = true ∧ neededClaims x ≠ []
  demands x := ∀ n ∈ neededClaims x, (claimsOf x).has n = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwLCJjb25zdW1lclBsbW5JZCI6eyJtY2MiOiIxMjMiLCJtbmMiOiI0NSJ9fQ.c2ln\",\"token_type\":\"Bearer\"}" [] [.known "claim that the NRF provides" "consumerPlmnId"] }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwfQ.c2ln\",\"token_type\":\"Bearer\"}" [] [.known "claim that the NRF provides" "consumerPlmnId"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalClaimsAreGiven.watch : Watch conditionalClaimsAreGiven where read := nrfMessages "conditional claims"

/-- The token request was for a given instance: it named one. -/
def forGivenInstance {a : String} (x : NrfSent a) : Bool := formValues x "targetNfInstanceId" != []
/-- The optional claims that this token may have: the S-NSSAIs and NSIs of the producer, and its applicable resource content filters, if the NRF provides them; its NF set if the NRF provides it and the audience is an NF type; the NF service set asked for, for a given instance; the RCF information, for a given instance; the time of issue; the interoperability indicators, for a VFL server. -/
def optionalClaims {a : String} (x : NrfSent a) : List String :=
  ["producerSnssaiList", "producerNsiList", "applicableResourceContentFilters"].filter (provides x) ++
  (if provides x "producerNfSetId" && (audienceType (claimsOf x)).isSome then ["producerNfSetId"] else []) ++
  (if forGivenInstance x && formValues x "targetNfServiceSetId" != [] then ["producerNfServiceSetId"] else []) ++
  (if forGivenInstance x then ["consumerRcfInfo"] else []) ++ ["iat"] ++ (if x.is .vflServer then ["interOpIndList"] else [])

/-- A token may have the optional claims of its case (`optionalClaims`). -/
abbrev optionalClaimsMayBeGiven : Rule (NrfSent "optional claims") where
  sources := [⟨"29.510", "6.3.5.2.4"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.byNrf = true ∧ x.json.has "access_token" = true
  demands x := ∃ n ∈ optionalClaims x, (claimsOf x).has n = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwLCJpYXQiOjE3NjcyMjIwMDB9.c2ln\",\"token_type\":\"Bearer\"}" }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwfQ.c2ln\",\"token_type\":\"Bearer\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalClaimsMayBeGiven.watch : Watch optionalClaimsMayBeGiven where read := nrfMessages "optional claims"

/-- The optional claims that this token does not have, their case being absent: the S-NSSAIs, NSIs, NF set and resource content filters of the producer when the NRF does not provide them; the NF set when the audience is a list of instances; the NF service set without a request for a given instance that named one; the resource content filters and the RCF information without a request for a given instance; the interoperability indicators outside the VFL cases. -/
def excludedClaims {a : String} (x : NrfSent a) : List String :=
  ["producerSnssaiList", "producerNsiList", "producerNfSetId", "applicableResourceContentFilters"].filter (fun n => x.known "claim that the NRF provides" != [] && !provides x n) ++
  (if (audienceType (claimsOf x)).isNone then ["producerNfSetId"] else []) ++
  (if !(forGivenInstance x && formValues x "targetNfServiceSetId" != []) then ["producerNfServiceSetId"] else []) ++
  (if !forGivenInstance x then ["consumerRcfInfo", "applicableResourceContentFilters"] else []) ++ (if x.isNot .vflServer then ["interOpIndList"] else [])

/-- A token does not have an optional claim outside the case for which the text allows it (`excludedClaims`). -/
abbrev optionalClaimsStayInTheirCase : Rule (NrfSent "claims out of their case") where
  sources := [⟨"29.510", "6.3.5.2.4"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.byNrf = true ∧ x.json.has "access_token" = true
  demands x := ∀ n ∈ excludedClaims x, (claimsOf x).has n = false
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOlsiNDk0N2E2OWEtZjYxYi00YmMxLWI5ZGEtNDdjOWM1ZDE0YjcwIl0sInNjb3BlIjoibnVkbS1zZG0iLCJleHAiOjE3NjcyMjU2MDB9.c2ln\",\"token_type\":\"Bearer\"}" }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOlsiNDk0N2E2OWEtZjYxYi00YmMxLWI5ZGEtNDdjOWM1ZDE0YjcwIl0sInNjb3BlIjoibnVkbS1zZG0iLCJleHAiOjE3NjcyMjU2MDAsInByb2R1Y2VyTmZTZXRJZCI6InNldDEudWRtc2V0LjVnYy5tbmMwNDUubWNjMTIzIn0.c2ln\",\"token_type\":\"Bearer\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalClaimsStayInTheirCase.watch : Watch optionalClaimsStayInTheirCase where read := nrfMessages "claims out of their case"

/-- The array claims, which have one element or more. -/
def arrayClaims : List String := ["producerSnssaiList", "producerNsiList", "analyticsIdList", "applicableResourceContentFilters", "interOpIndList"]
/-- The claims are of their cardinality: the arrays and the map of RCF information are not empty, nor any array in that map; `iat` is an integer; each interoperability indicator has its Analytics ID and one vendor or more. -/
def claimsWellFormed (c : Json) : Bool :=
  arrayClaims.all (fun n => (c.values n).all fun v => !v.items.isEmpty) && (c.values "consumerRcfInfo").all (fun | .object l => !l.isEmpty && l.all (fun (_, v) => !v.items.isEmpty) | _ => false) &&
  c.atMostOne "iat" Json.isInteger && (elementsAt c "interOpIndList").all isInterInd

/-- In the claims of a token, the arrays have one element or more, as has the map of RCF information and each of its arrays; `iat` is an integer; an interoperability indicator has its Analytics ID and its list of vendors. -/
abbrev claimsHaveTheirCardinality : Rule (NrfSent "cardinality of claims") where
  sources := [⟨"29.510", "6.3.5.2.4"⟩, ⟨"29.510", "6.3.5.2.6"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.json.has "access_token" = true
  demands x := claimsWellFormed (claimsOf x) = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwLCJpYXQiOjE3NjcyMjIwMDB9.c2ln\",\"token_type\":\"Bearer\"}" }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwLCJwcm9kdWNlclNuc3NhaUxpc3QiOltdfQ.c2ln\",\"token_type\":\"Bearer\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def claimsHaveTheirCardinality.watch : Watch claimsHaveTheirCardinality where read := nrfMessages "cardinality of claims"

/-- The claims that a producer ignores when it does not understand them. The text does not say it of sourceNfInstanceId and those after it in the table. -/
def ignorableClaims : List String := ["consumerPlmnId", "consumerSnpnId", "producerPlmnId", "producerSnpnId", "producerSnssaiList", "producerNsiList", "producerNfSetId", "producerNfServiceSetId"]

/-- A producer that receives in a token one of these claims (`ignorableClaims`) and does not understand it ignores it. -/
abbrev unknownClaimsAreIgnored : Rule (NrfDecided .ignoresClaim) where
  sources := [⟨"29.510", "6.3.5.2.4"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.about ∈ ignorableClaims ∧ x.is .claimNotUnderstood = true
  demands x := x.done = true
  respected := { nfType := "UDM", about := "producerNsiList", told := [(.claimNotUnderstood, true)], done := true }
  broken := { nfType := "UDM", about := "consumerPlmnId", told := [(.claimNotUnderstood, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownClaimsAreIgnored.watch : Watch unknownClaimsAreIgnored where read := nrfDecided .ignoresClaim

/-- An NRF that supports roaming and interconnection, between consumers and producers of different PLMNs or SNPNs, supports giving the PLMN and SNPN IDs of the consumer and of the producer in tokens. -/
abbrev roamingNrfProvidesNetworkClaims : Rule (NrfDecided .providesClaim) where
  sources := [⟨"29.510", "6.3.5.2.4"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .supportsRoaming = true ∧ x.about ∈ ["consumerPlmnId", "consumerSnpnId", "producerPlmnId", "producerSnpnId"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "producerPlmnId", told := [(.supportsRoaming, true)], done := true }
  broken := { nfType := "NRF", about := "consumerSnpnId", told := [(.supportsRoaming, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roamingNrfProvidesNetworkClaims.watch : Watch roamingNrfProvidesNetworkClaims where read := nrfDecided .providesClaim

/-! ## Endpoints and keys -/

/-- The NRF supports both endpoints of its AccessToken service, that of tokens and that of key retrieval. -/
abbrev tokenEndpointsAreSupported : Rule (NrfDecided .supportsEndpoint) where
  sources := [⟨"29.510", "6.3.4.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["token", "retrieve-key"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "retrieve-key", done := true }
  broken := { nfType := "NRF", about := "token", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenEndpointsAreSupported.watch : Watch tokenEndpointsAreSupported where read := nrfDecided .supportsEndpoint

/-- The header parameters of a key request: a map of texts, with one entry or more. -/
def headerParametersOk (j : Json) : Bool := match j.values "headerParameters" with | [.object l] => !l.isEmpty && l.all fun (_, v) => v.isString | _ => false

/-- A request for a key names the issuer of the token by its NF instance ID, a UUID, and gives a map of one header parameter or more, each a text under the name of the parameter. -/
abbrev keyRequestNamesItsIssuer : Rule (NrfSent "content of a key request") where
  sources := [⟨"29.510", "6.3.4.3.2"⟩, ⟨"29.510", "6.3.5.2.7"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.asksFor [.retrieveKey] = true
  demands x := (textAt x.json "issuer").any uuid.accepts = true ∧ headerParametersOk x.json = true
  respected := { sent := nrfAsk .retrieveKey "{\"issuer\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b67\",\"headerParameters\":{\"kid\":\"k1\"}}" }
  broken := { sent := nrfAsk .retrieveKey "{\"issuer\":\"nrf1\",\"headerParameters\":{}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyRequestNamesItsIssuer.watch : Watch keyRequestNamesItsIssuer where read := nrfMessages "content of a key request"

/-- The answer of the NRF to a key request with this multipart body and boundary `b`. -/
def multipartKey (body : String) (typed : Bool := true) : SbiSent :=
  { sender := anNrf, next := some aConsumer, request := nrfRequest .retrieveKey (to := anNrf),
    response := some { status := 200, headers := [("content-type", "multipart/related; boundary=b" ++ (if typed then "; type=\"application/json\"" else ""))], body := ascii body } }

/-- The values of `contentId` in a JSON value. -/
def contentIdsIn (j : Json) : List String := (objectsIn 16 j).filterMap (textAt · "contentId")
/-- A Content-ID without its angle brackets. -/
def bareId (s : String) : String := match s.toList with | '<' :: r => String.ofList (r.takeWhile (· != '>')) | _ => s
/-- The multipart message is as 6.3.3.4 asks: its `type` parameter is "application/json"; the first part is JSON; one binary part or more follow, each with a Content-ID that a `contentId` of the JSON part gives. -/
def multipartWellFormed (headers : List (String × String)) (body : List UInt8) : Bool :=
  let ps := multipartParts headers body; let root := rootJson headers body
  ((Http.header headers "content-type").any fun v => ((mediaParameters v).find? (·.1 == "type")).any (·.2 == "application/json")) &&
  (ps.head?.any fun (h, _) => (Http.mediaType h) == some "application/json") && root.isObject && ps.length ≥ 2 &&
  (ps.drop 1).all fun (h, _) => (Http.header h "content-id").any fun c => (contentIdsIn root).contains (bareId c)

/-- A key with a certificate or a chain comes in a multipart/related message whose `type` parameter is "application/json"; the JSON part is the root and comes first, followed by one binary part or more; each binary part has a Content-ID, which an attribute of the JSON part refers to. -/
abbrev multipartKeyIsWellFormed : Rule (NrfSent "multipart key") where
  sources := [⟨"29.510", "6.3.3.2.2"⟩, ⟨"29.510", "6.3.3.4"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.retrieveKey] = true ∧ x.status = 200 ∧ Http.mediaType x.sent.headers = some "multipart/related"
  demands x := multipartWellFormed x.sent.headers x.sent.body = true
  respected := { sent := multipartKey "--b\r\nContent-Type: application/json\r\n\r\n{\"x509Cert\":{\"contentId\":\"c1\"}}\r\n--b\r\nContent-Type: application/pkix-cert\r\nContent-ID: <c1>\r\n\r\n0\r\n--b--" }
  broken := { sent := multipartKey "--b\r\nContent-Type: application/pkix-cert\r\nContent-ID: <c1>\r\n\r\n0\r\n--b--" false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multipartKeyIsWellFormed.watch : Watch multipartKeyIsWellFormed where read := nrfMessages "multipart key"

/-- A text of the base64 alphabet, in groups of four, with padding at the end only. -/
def isBase64Text (s : String) : Bool :=
  let cs := s.toList; let core := cs.reverse.dropWhile (· == '=')
  !cs.isEmpty && cs.length % 4 == 0 && cs.length - core.length ≤ 2 && core.all fun c => c.isAlphanum || c == '+' || c == '/'
/-- The media type of the part that this reference names. -/
def partTypeOf (headers : List (String × String)) (body : List UInt8) (ref : Json) : Option String :=
  ((multipartParts headers body).find? fun (h, _) => (Http.header h "content-id").any fun c => (textAt ref "contentId").any (· == bareId c)).bind fun (h, _) => Http.mediaType h
/-- The key is encoded as said: a raw public key in base64; an X.509 certificate in a part of type pkix-cert; a certificate chain in a part of type pkcs7-mime. -/
def keysEncoded (headers : List (String × String)) (body : List UInt8) : Bool :=
  let root := rootJson headers body
  (root.values "rawPubKey").all (fun v => v.string?.any isBase64Text) && (root.values "x509Cert").all (fun r => partTypeOf headers body r == some "application/pkix-cert") &&
  (root.values "certChain").all fun r => partTypeOf headers body r == some "application/pkcs7-mime"

/-- In the answer to a key request, a raw public key is in base64; the reference to an X.509 certificate names a binary part of type "application/pkix-cert", that to a certificate chain one of type "application/pkcs7-mime". -/
abbrev keysHaveTheirEncoding : Rule (NrfSent "encoding of a key") where
  sources := [⟨"29.510", "6.3.5.2.8"⟩, ⟨"29.510", "6.3.5.5.1"⟩, ⟨"29.510", "6.3.5.5.2"⟩, ⟨"29.510", "6.3.5.5.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.retrieveKey] = true ∧ x.status = 200
  demands x := keysEncoded x.sent.headers x.sent.body = true
  respected := { sent := nrfReply .retrieveKey 200 "{\"rawPubKey\":\"MFkwEwYHKoZIzj0CAQ==\"}" }
  broken := { sent := multipartKey "--b\r\nContent-Type: application/json\r\n\r\n{\"certChain\":{\"contentId\":\"c1\"}}\r\n--b\r\nContent-Type: application/pkix-cert\r\nContent-ID: <c1>\r\n\r\n0\r\n--b--" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keysHaveTheirEncoding.watch : Watch keysHaveTheirEncoding where read := nrfMessages "encoding of a key"

/-- The cause that the NRF gives when it answers a key request with this code. -/
def keyCause (status : Nat) : Option String := if status == 400 then some "KEY_IDENTIFICATION_FAIL" else if status == 404 then some "UNKNOWN_ISSUER" else none

/-- The NRF that finds no key for the information of a key request answers 400 with the cause KEY_IDENTIFICATION_FAIL; for an issuer that it does not know, 404 with UNKNOWN_ISSUER. -/
abbrev keyErrorsNameTheirCause : Rule (NrfSent "cause of a key error") where
  sources := [⟨"29.510", "6.3.4.3.2"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.answersTo [.retrieveKey] = true ∧ x.byNrf = true ∧ (keyCause x.status).isSome = true
  demands x := textAt x.json "cause" = keyCause x.status
  respected := { sent := nrfReply .retrieveKey 404 "{\"cause\":\"UNKNOWN_ISSUER\"}" }
  broken := { sent := nrfReply .retrieveKey 404 "{\"status\":404}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyErrorsNameTheirCause.watch : Watch keyErrorsNameTheirCause where read := nrfMessages "cause of a key error"

/-! ## Identities -/

/-- The NF instance IDs in the messages of the token and bootstrapping endpoints: those of the form, of the claims and of the key request, and `nrfInstanceId` of the bootstrapping information. -/
def instanceIdsOf {a : String} (x : NrfSent a) : List String :=
  if x.isRequest then (["nfInstanceId", "targetNfInstanceId", "sourceNfInstanceId"].flatMap (formValues x ·)) ++ (textAt x.json "issuer").toList
  else (["iss", "sub", "sourceNfInstanceId"].filterMap (textAt (claimsOf x) ·)) ++ audienceIds (claimsOf x) ++ (textAt x.json "nrfInstanceId").toList

/-- The sender writes the hexadecimal letters of the NF instance IDs of the token, key and bootstrapping messages in lower case. -/
abbrev instanceIdsAreInLowerCase : Rule (NrfSent "case of instance IDs") where
  sources := [⟨"29.510", "6.3.5.1"⟩, ⟨"29.510", "6.4.6.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "NRF"]
  applies x := x.opIn [.getToken, .retrieveKey, .bootstrap] = true ∧ instanceIdsOf x ≠ []
  demands x := ∀ i ∈ instanceIdsOf x, i.toList = Http.lower i.toList
  respected := { sent := nrfAsk .retrieveKey "{\"issuer\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b67\",\"headerParameters\":{\"kid\":\"k1\"}}" }
  broken := { sent := nrfAsk .retrieveKey "{\"issuer\":\"4947A69A-f61b-4bc1-b9da-47c9c5d14b67\",\"headerParameters\":{\"kid\":\"k1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instanceIdsAreInLowerCase.watch : Watch instanceIdsAreInLowerCase where read := nrfMessages "case of instance IDs"

/-- A node other than the NRF that receives an NF instance ID with upper-case letters in a token, a key request or bootstrapping information treats it without regard to case. The NRF does so by `upperCaseIsAccepted`. -/
abbrev instanceIdsAreReadWithoutCase : Rule (NrfDecided .treatsAsLowerCase) where
  sources := [⟨"29.510", "6.3.5.1"⟩, ⟨"29.510", "6.4.6.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.byNrf = false ∧ x.is .upperCaseUuid = true
  demands x := x.done = true
  respected := { nfType := "UDM", told := [(.upperCaseUuid, true)], done := true }
  broken := { nfType := "UDM", told := [(.upperCaseUuid, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instanceIdsAreReadWithoutCase.watch : Watch instanceIdsAreReadWithoutCase where read := nrfDecided .treatsAsLowerCase

end FiveG.Nrf
