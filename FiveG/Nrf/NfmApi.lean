import FiveG.Nrf.Answers
import FiveG.Nrf.Notifications

/-! The Nnrf_NFManagement API (29.510 6.1), with what its three APIs share: the version in its URIs, the clauses that it follows, its media types, entity tags, query parameters and headers, its errors, its security and its features.
What clause 5 already asks of the same messages stays in `Requests.lean`, `Answers.lean` and `Notifications.lean`, whose rules name the clauses of 6.1 that ask the same. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-- The operations of the NFManagement service. -/
def nfmOps : List NrfOp := [.putProfile, .updateProfile, .heartBeat, .deregister, .putSharedData, .updateSharedData, .deregisterSharedData, .subscribe, .updateSubscription, .unsubscribe, .notifyStatus, .listInstances,
  .checkCapabilities, .retrieveProfile, .retrieveSharedData, .retrieveSharedDataList]
/-- The operations of the three APIs of clauses 6.1, 6.3 and 6.4. -/
def apiOps : List NrfOp := nfmOps ++ [.getToken, .retrieveKey, .bootstrap]

/-! ## The version in the URI -/

/-- The version that comes after `nnrf-nfm` in the path of a request; none if the API name is not there. -/
def nfmVersion (path : List String) : Option String := (afterSegment "nnrf-nfm" path).bind List.head?

/-- The path of a request on the NFManagement API has the version "v1" after the API name. -/
abbrev nfmUriHasVersionOne : Rule (NrfSent "version of the NFManagement URI") where
  sources := [⟨"29.510", "6.1.1"⟩, ⟨"29.510", "6.1.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NRF"]
  applies x := x.asksFor (nfmOps.filter (· ≠ .notifyStatus)) = true ∧ (nfmVersion x.request.path).isSome = true
  demands x := nfmVersion x.request.path = some "v1"
  respected := { sent := nrfAsk .listInstances }
  broken := { sent := { nrfAsk .listInstances with request := { nrfRequest .listInstances with path := ["nnrf-nfm", "v2", "nf-instances"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfmUriHasVersionOne.watch : Watch nfmUriHasVersionOne where read := nrfMessages "version of the NFManagement URI"

/-! ## What the APIs follow elsewhere -/

/-- The clauses to which the APIs send for a matter, as `appliesClause` names them: HTTP/2 and its transport (29.500 5 and 5.3), the OpenAPI files of annex A, the mandatory standard headers (29.500 5.2.2.2), the delivery of notifications (29.500 6.2), HTTP error handling (29.500 5.2.4), protocol errors (29.500 5.2.7) and the headers of IETF RFC 6749 4.4 for the token API. The error handling of IETF RFC 6749 is for the NRF, that of 29.500 5.2.7.4 for SCPs and SEPPs (`followsCommonClause`). -/
def commonClauses : List String := ["29.500 5", "29.500 5.3", "29.510 A", "29.500 5.2.2.2", "29.500 6.2", "29.500 5.2.4", "29.500 5.2.7", "RFC 6749 4.4"]
/-- The clause applies to this node. -/
def followsCommonClause (x : NrfDecided .appliesClause) : Bool :=
  commonClauses.contains x.about || (x.about == "RFC 6749" && x.byNrf) || (x.about == "29.500 5.2.7.4" && (x.kind == .scp || x.kind == .sepp))

/-- The nodes of the three APIs follow the clauses to which they send (`commonClauses`): HTTP/2 as 29.500 says, carried as 29.500 5.3 says; messages and bodies as the OpenAPI files of annex A define them; support of the mandatory standard headers, for the NFManagement and Bootstrapping APIs; delivery of the notifications of NFManagement as 29.500 6.2 says; HTTP error handling as 29.500 5.2.4 says, for NFManagement; protocol errors as 29.500 5.2.7 says, for NFManagement and AccessToken; for AccessToken, the headers of IETF RFC 6749 4.4, its error handling for errors that the NRF returns, and that of 29.500 5.2.7.4 for those of SCPs and SEPPs. -/
abbrev commonClausesAreApplied : Rule (NrfDecided .appliesClause) where
  sources := [⟨"29.510", "6.1.2.1"⟩, ⟨"29.510", "6.1.2.2.1"⟩, ⟨"29.510", "6.1.5.1"⟩, ⟨"29.510", "6.1.7.1"⟩, ⟨"29.510", "6.1.7.2"⟩, ⟨"29.510", "6.3.3.1"⟩, ⟨"29.510", "6.3.3.2.1"⟩, ⟨"29.510", "6.3.6.1"⟩, ⟨"29.510", "6.3.6.2"⟩,
    ⟨"29.510", "6.4.2.1"⟩, ⟨"29.510", "6.4.2.2.1"⟩]
  strength := .must
  actors := ["NRF", "NF service consumer", "SCP", "SEPP"]
  applies x := followsCommonClause x = true
  demands x := x.done = true
  respected := { kind := .scp, nfType := "SCP", about := "29.500 5.2.7.4", done := true }
  broken := { nfType := "AMF", about := "29.500 5.2.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonClausesAreApplied.watch : Watch commonClausesAreApplied where read := nrfDecided .appliesClause

/-- What gzip support this node is advised to have: in requests and responses, every node of the NFManagement API; the NRF also says it in Accept-Encoding, as 29.500 6.9 says; a consumer also in the notifications that it receives. -/
def gzipAdvised (x : NrfDecided .supportsGzip) : Bool :=
  x.about == "requests" || x.about == "responses" || (x.about == "indication in Accept-Encoding" && x.byNrf) || (x.about == "notifications received" && !x.byNrf)

/-- The NRF and the consumers of the NFManagement API support gzip coding in requests and in responses; the NRF says so in Accept-Encoding as 29.500 6.9 describes it; a consumer also supports it in the notifications that the NRF sends to it. -/
abbrev gzipShouldBeSupported : Rule (NrfDecided .supportsGzip) where
  sources := [⟨"29.510", "6.1.2.2.3"⟩]
  strength := .should
  actors := ["NRF", "NF service consumer"]
  applies x := x.kind = .nf ∧ gzipAdvised x = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "notifications received", done := true }
  broken := { nfType := "NRF", about := "indication in Accept-Encoding", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gzipShouldBeSupported.watch : Watch gzipShouldBeSupported where read := nrfDecided .supportsGzip

/-- The content types of each API, as `supportsContentType` names them, in lower case. -/
def apiContentTypes : List String := ["nnrf-nfm application/json", "nnrf-nfm application/problem+json", "nnrf-nfm application/json-patch+json", "nnrf-nfm application/3gpphal+json",
  "nnrf-oauth2 application/x-www-form-urlencoded", "nnrf-oauth2 application/json", "nnrf-oauth2 multipart/related", "nnrf-oauth2 application/pkix-cert", "nnrf-oauth2 application/pkcs7-mime",
  "nnrf-bootstrapping application/json", "nnrf-bootstrapping application/problem+json", "nnrf-bootstrapping application/3gpphal+json"]

/-- The nodes of an API support its content types (`apiContentTypes`). NFManagement: JSON, Problem Details, JSON Patch and the 3GPP hypermedia format. AccessToken: forms in x-www-form-urlencoded, JSON, and multipart/related messages whose binary parts carry an X.509 certificate (pkix-cert) or a certificate chain (pkcs7-mime). Bootstrapping: JSON, Problem Details and the 3GPP hypermedia format. -/
abbrev contentTypesAreSupported : Rule (NrfDecided .supportsContentType) where
  sources := [⟨"29.510", "6.1.2.2.2"⟩, ⟨"29.510", "6.3.3.2.2"⟩, ⟨"29.510", "6.3.3.4"⟩, ⟨"29.510", "6.3.5.5.1"⟩, ⟨"29.510", "6.4.2.2.2"⟩]
  strength := .must
  actors := ["NRF", "NF service consumer"]
  applies x := x.kind = .nf ∧ x.about ∈ apiContentTypes
  demands x := x.done = true
  respected := { nfType := "NRF", about := "nnrf-oauth2 multipart/related", done := true }
  broken := { nfType := "AMF", about := "nnrf-nfm application/json-patch+json", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contentTypesAreSupported.watch : Watch contentTypesAreSupported where read := nrfDecided .supportsContentType

/-! ## Media types and entity tags -/

/-- The media types with which the body of this message is signalled, in lower case: the form of a token request; JSON Patch in a PATCH request; the AccessTokenErr of a token request that failed with 400 or 401, which is JSON; Problem Details in the other errors; the 3GPP hypermedia format for the list of NF instances and for bootstrapping information; JSON or multipart/related for a key; JSON otherwise. -/
def mediaTypesFor {a : String} (x : NrfSent a) : List String :=
  if x.isRequest then
    if x.opIn [.getToken] then ["application/x-www-form-urlencoded"] else if x.request.method == "PATCH" then ["application/json-patch+json"] else ["application/json"]
  else if 400 ≤ x.status then
    if x.opIn [.getToken] && (x.status == 400 || x.status == 401) && x.json.has "error" then ["application/json"] else ["application/problem+json"]
  else if x.opIn [.listInstances, .bootstrap] && x.status == 200 then ["application/3gpphal+json"]
  else if x.opIn [.retrieveKey] && x.status == 200 then ["application/json", "multipart/related"]
  else ["application/json"]

/-- A body of a message of the three APIs is signalled with its media type (`mediaTypesFor`): JSON as "application/json", Problem Details in a response as "application/problem+json", JSON Patch in a request as "application/json-patch+json", the 3GPP hypermedia format in a response as "application/3gppHal+json", the token request as "application/x-www-form-urlencoded", and a key with its binary parts as "multipart/related". -/
abbrev bodyHasItsMediaType : Rule (NrfSent "media type of a body") where
  sources := [⟨"29.510", "6.1.2.2.2"⟩, ⟨"29.510", "6.3.3.2.2"⟩, ⟨"29.510", "6.3.4.2.2"⟩, ⟨"29.510", "6.3.5.1"⟩, ⟨"29.510", "6.4.2.2.2"⟩, ⟨"29.510", "6.4.3.2.3.1"⟩, ⟨"29.510", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF", "NF service consumer", "SCP", "SEPP"]
  applies x := x.opIn apiOps = true ∧ x.sent.body ≠ []
  demands x := (Http.mediaType x.sent.headers).any (mediaTypesFor x).contains = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm" }
  broken := { sent := nrfReply .getToken 400 "{\"error\":\"invalid_request\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodyHasItsMediaType.watch : Watch bodyHasItsMediaType where read := nrfMessages "media type of a body"

/-- An entity tag that is a strong validator: it does not start with the weak mark `W/`. -/
def isStrongTag (t : String) : Bool := !startsWithText t "W/"

/-- An ETag header in a response of the NFManagement or Bootstrapping API is a strong validator, generated by the server. -/
abbrev entityTagIsStrong : Rule (NrfSent "strength of an entity tag") where
  sources := [⟨"29.510", "6.1.2.2.4"⟩, ⟨"29.510", "6.1.3.2.3.1"⟩, ⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.3.3.2"⟩, ⟨"29.510", "6.1.3.3.3.3"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩,
    ⟨"29.510", "6.1.3.6.3.3"⟩, ⟨"29.510", "6.4.2.2.4"⟩, ⟨"29.510", "6.4.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.isRequest = false ∧ x.opIn (nfmOps ++ [.bootstrap]) = true ∧ (x.header "etag").isSome = true
  demands x := ∀ t ∈ x.header "etag", isStrongTag t = true
  respected := { sent := nrfReply .updateProfile 204 "" [("etag", "\"7\"")] }
  broken := { sent := nrfReply .updateProfile 204 "" [("etag", "W/\"7\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entityTagIsStrong.watch : Watch entityTagIsStrong where read := nrfMessages "strength of an entity tag"

/-- A successful response of the NFManagement API to the creation or the update of a resource, a heart-beat excepted, has an ETag header; so has a response 200 of the Bootstrapping API. -/
abbrev entityTagShouldBeGiven : Rule (NrfSent "entity tag of a creation or update") where
  sources := [⟨"29.510", "6.1.2.2.4"⟩, ⟨"29.510", "6.4.2.2.4"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.answersTo [.putProfile, .updateProfile, .putSharedData, .updateSharedData, .subscribe, .updateSubscription] = true ∧ x.succeeds = true ∨ x.answersTo [.bootstrap] = true ∧ x.status = 200
  demands x := (x.header "etag").isSome = true
  respected := { sent := nrfReply .updateProfile 204 "" [("etag", "\"7\"")] }
  broken := { sent := nrfReply .updateProfile 204 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entityTagShouldBeGiven.watch : Watch entityTagShouldBeGiven where read := nrfMessages "entity tag of a creation or update"

/-- The response 200 that gives the list of NF instances, a profile or shared data may have an ETag header. -/
abbrev readingMayHaveAnEntityTag : Rule (NrfSent "entity tag of a reading") where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩, ⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.listInstances, .retrieveProfile, .retrieveSharedData] = true ∧ x.status = 200
  demands x := (x.header "etag").isSome = true
  respected := { sent := nrfReply .retrieveSharedData 200 "{\"sharedDataId\":\"4ace9d34-2c69-4f99-92d5-a73a3fe8e23b\"}" [("etag", "\"3\"")] }
  broken := { sent := nrfReply .retrieveSharedData 200 "{\"sharedDataId\":\"4ace9d34-2c69-4f99-92d5-a73a3fe8e23b\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readingMayHaveAnEntityTag.watch : Watch readingMayHaveAnEntityTag where read := nrfMessages "entity tag of a reading"

/-- A response to a heart-beat has no ETag header. -/
abbrev heartBeatAnswerHasNoEntityTag : Rule (NrfSent "entity tag in the answer to a heart-beat") where
  sources := [⟨"29.510", "6.1.2.2.4"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.heartBeat] = true
  demands x := (x.header "etag").isSome = false
  respected := { sent := nrfReply .heartBeat 204, intent := some .heartBeat }
  broken := { sent := nrfReply .heartBeat 204 "" [("etag", "\"7\"")], intent := some .heartBeat }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartBeatAnswerHasNoEntityTag.watch : Watch heartBeatAnswerHasNoEntityTag where read := nrfMessages "entity tag in the answer to a heart-beat"

/-! ## The list of NF instances -/

/-- A request for the list of NF instances with a limit also restricts the NF type. -/
abbrev limitGoesWithType : Rule (NrfSent "limit of a list") where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.asksFor [.listInstances] = true ∧ x.asked "limit" ≠ []
  demands x := x.asked "nf-type" ≠ []
  respected := { sent := nrfAsk .listInstances (query := some "nf-type=AMF&limit=10") }
  broken := { sent := nrfAsk .listInstances (query := some "limit=10") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitGoesWithType.watch : Watch limitGoesWithType where read := nrfMessages "limit of a list"

/-- A request for a page of the list of NF instances, with page-number and page-size, has no limit. -/
abbrev pagesExcludeLimit : Rule (NrfSent "limit beside pages") where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.listInstances] = true ∧ x.asked "page-number" ≠ [] ∧ x.asked "page-size" ≠ []
  demands x := x.asked "limit" = []
  respected := { sent := nrfAsk .listInstances (query := some "page-number=1&page-size=100") }
  broken := { sent := nrfAsk .listInstances (query := some "page-number=1&page-size=100&limit=10") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagesExcludeLimit.watch : Watch pagesExcludeLimit where read := nrfMessages "limit beside pages"

/-- A request for the list of NF instances has page-number and page-size both, or neither; it has both when the consumer retrieves the list page by page. -/
abbrev pageParametersComeTogether : Rule (NrfSent "pages of a list") where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.listInstances] = true
  demands x := (x.asked "page-number" = []) = (x.asked "page-size" = []) ∧ (x.is .pagedRetrieval = true → x.asked "page-number" ≠ [])
  respected := { sent := nrfAsk .listInstances (query := some "page-number=2&page-size=100"), told := [(.pagedRetrieval, true)] }
  broken := { sent := nrfAsk .listInstances (query := some "page-number=2") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pageParametersComeTogether.watch : Watch pageParametersComeTogether where read := nrfMessages "pages of a list"

/-- The query parameters of the GET requests of the NFManagement API, each of which comes at most once: those of the list, of a profile and of shared data, and those of a set of shared data. -/
def nfmQueryNames : List (NrfOp × List String) := [(.listInstances, ["nf-type", "limit", "page-number", "page-size"]), (.retrieveProfile, ["requester-features"]), (.retrieveSharedData, ["requester-features"]),
  (.retrieveSharedDataList, ["shared-data-ids", "supported-features"])]
/-- A text of decimal digits whose value is at least 1. -/
def isPositive (s : String) : Bool := !s.toList.isEmpty && s.toList.all Char.isDigit && s.toList.any (· != '0')
/-- Each query parameter of the request comes at most once, and a page number or a page size is a positive integer. -/
def queryWellFormed {a : String} (x : NrfSent a) : Bool :=
  nfmQueryNames.all (fun (o, names) => !x.opIn [o] || names.all fun n => (x.asked n).length ≤ 1) && ((x.asked "page-number") ++ x.asked "page-size").all isPositive

/-- In the GET requests of the NFManagement API, each query parameter of the tables comes at most once: nf-type, limit, page-number and page-size for the list, requester-features for a profile or shared data, shared-data-ids and supported-features for a set of shared data. A page number and a page size are at least 1; pages are numbered from 1. -/
abbrev nfmQueryParametersHaveTheirForm : Rule (NrfSent "form of the query of NFManagement") where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩, ⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩, ⟨"29.510", "6.1.3.7.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.listInstances, .retrieveProfile, .retrieveSharedData, .retrieveSharedDataList] = true
  demands x := queryWellFormed x = true
  respected := { sent := nrfAsk .listInstances (query := some "nf-type=SMF&page-number=1&page-size=50") }
  broken := { sent := nrfAsk .listInstances (query := some "page-number=0&page-size=50") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfmQueryParametersHaveTheirForm.watch : Watch nfmQueryParametersHaveTheirForm where read := nrfMessages "form of the query of NFManagement"

/-- The same URIs, in any order. -/
def sameUris (a b : List String) : Bool := a.all b.contains && b.all a.contains

/-- An NRF that supports pages answers a request for a page with the same items as before for the same query parameters, as long as the ETag of the collection has not changed. -/
abbrev samePageGivesTheSameItems : Rule (NrfSent "same page again") where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.listInstances] = true ∧ x.status = 200 ∧ x.asked "page-number" ≠ [] ∧ x.is .samePageAsked = true
  demands x := sameUris (listedUris x.json) (x.known "URI given before for the same page") = true
  respected := { sent := nrfReply .listInstances 200 "{\"_links\":{\"item\":[{\"href\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}]}}" [] [.known "URI given before for the same page" "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64"] (request := nrfRequest .listInstances (query := some "page-number=1&page-size=1")), told := [(.samePageAsked, true)] }
  broken := { sent := nrfReply .listInstances 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances\"}}}" [] [.known "URI given before for the same page" "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64"] (request := nrfRequest .listInstances (query := some "page-number=1&page-size=1")), told := [(.samePageAsked, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def samePageGivesTheSameItems.watch : Watch samePageGivesTheSameItems where read := nrfMessages "same page again"

/-- When NF instances were added to the NRF or removed from it, the ETag of the list differs from the one given before. -/
abbrev listEntityTagFollowsTheList : Rule (NrfSent "entity tag of the list") where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.listInstances] = true ∧ x.status = 200 ∧ (x.header "etag").isSome = true ∧ x.is .listChanged = true
  demands x := ∀ t ∈ x.header "etag", t ∉ x.known "earlier entity tag of the list"
  respected := { sent := nrfReply .listInstances 200 "{\"_links\":{}}" [("etag", "\"8\"")] [.known "earlier entity tag of the list" "\"7\""], told := [(.listChanged, true)] }
  broken := { sent := nrfReply .listInstances 200 "{\"_links\":{}}" [("etag", "\"7\"")] [.known "earlier entity tag of the list" "\"7\""], told := [(.listChanged, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listEntityTagFollowsTheList.watch : Watch listEntityTagFollowsTheList where read := nrfMessages "entity tag of the list"

/-- The names of the members of the links of a list. -/
def linkNames (j : Json) : List String := (j.values "_links").flatMap fun | .object l => l.map (·.1) | _ => []

/-- When no NF instance is to be listed, the list has no `_links`, or `_links` with only "self" and no "item". -/
abbrev emptyListHasOnlySelf : Rule (NrfSent "empty list") where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.listInstances] = true ∧ x.status = 200 ∧ x.is .nothingMatches = true
  demands x := x.json.has "_links" = false ∨ linkNames x.json = ["self"]
  respected := { sent := nrfReply .listInstances 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances\"}},\"totalItemCount\":0}", told := [(.nothingMatches, true)] }
  broken := { sent := nrfReply .listInstances 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances\"},\"item\":[]}}", told := [(.nothingMatches, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyListHasOnlySelf.watch : Watch emptyListHasOnlySelf where read := nrfMessages "empty list"

/-- A consumer that receives another ETag during the retrieval of pages concludes that the list of NF instances in the NRF has changed. -/
abbrev otherTagMeansAnotherList : Rule (NrfDecided .concludesListChanged) where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .otherListTagReceived = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.otherListTagReceived, true)], done := true }
  broken := { nfType := "AMF", told := [(.otherListTagReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTagMeansAnotherList.watch : Watch otherTagMeansAnotherList where read := nrfDecided .concludesListChanged

/-- Such a consumer may start the retrieval of pages again. -/
abbrev pagingMayRestart : Rule (NrfDecided .restartsPaging) where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .otherListTagReceived = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.otherListTagReceived, true)], done := true }
  broken := { nfType := "AMF", told := [(.otherListTagReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingMayRestart.watch : Watch pagingMayRestart where read := nrfDecided .restartsPaging

/-! ## Headers -/

/-- The consumer supports at least one feature: a digit of its bitmask is not zero. -/
def supportsSomeFeature (features : List String) : Bool := features.any fun f => f.toList.any (· != '0')

/-- A consumer that supports at least one feature of the NFManagement API gives them in requester-features when it reads a profile or shared data. -/
abbrev requesterFeaturesAreTold : Rule (NrfSent "features of the requester") where
  sources := [⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.retrieveProfile, .retrieveSharedData] = true ∧ supportsSomeFeature (x.known "supported features of the consumer") = true
  demands x := x.asked "requester-features" ≠ []
  respected := { sent := nrfAsk .retrieveProfile (query := some "requester-features=200") (facts := [.known "supported features of the consumer" "200"]) }
  broken := { sent := nrfAsk .retrieveProfile (facts := [.known "supported features of the consumer" "200"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requesterFeaturesAreTold.watch : Watch requesterFeaturesAreTold where read := nrfMessages "features of the requester"

/-- The headers about encodings that the tables allow for a message: both in the PUT and PATCH requests of profiles and shared data, in their responses 200 and 201, and in the request and the response 201 of a subscription; only Accept-Encoding in a response 204 to a PATCH and in the responses 200 and 204 to OPTIONS; only Content-Encoding in the PATCH of a subscription. -/
def encodingHeadersFor {a : String} (x : NrfSent a) : List String :=
  if x.asksFor [.putProfile, .updateProfile, .heartBeat, .putSharedData, .updateSharedData, .subscribe] then ["content-encoding", "accept-encoding"]
  else if x.asksFor [.updateSubscription] then ["content-encoding"]
  else if x.answersTo [.putProfile, .updateProfile, .heartBeat, .putSharedData, .updateSharedData] && (x.status == 200 || x.status == 201) then ["content-encoding", "accept-encoding"]
  else if x.answersTo [.subscribe] && x.status == 201 then ["content-encoding", "accept-encoding"]
  else if x.answersTo [.updateProfile, .heartBeat, .updateSharedData] && x.status == 204 then ["accept-encoding"]
  else if x.answersTo [.checkCapabilities] && (x.status == 200 || x.status == 204) then ["accept-encoding"]
  else []

/-- The messages of the tables of NFManagement that allow Content-Encoding or Accept-Encoding may have them (`encodingHeadersFor`). -/
abbrev encodingHeadersMayBeGiven : Rule (NrfSent "encoding headers") where
  sources := [⟨"29.510", "6.1.3.2.3.2"⟩, ⟨"29.510", "6.1.3.3.3.2"⟩, ⟨"29.510", "6.1.3.3.3.3"⟩, ⟨"29.510", "6.1.3.4.3.1"⟩, ⟨"29.510", "6.1.3.5.3.2"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩, ⟨"29.510", "6.1.3.6.3.3"⟩]
  strength := .may
  actors := ["NRF", "NF service consumer"]
  applies x := encodingHeadersFor x ≠ []
  demands x := ∃ h ∈ encodingHeadersFor x, (x.header h).isSome = true
  respected := { sent := nrfReply .checkCapabilities 204 "" [("accept-encoding", "gzip")] }
  broken := { sent := nrfReply .checkCapabilities 204 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encodingHeadersMayBeGiven.watch : Watch encodingHeadersMayBeGiven where read := nrfMessages "encoding headers"

/-- The Location of a resource created by this answer is an absolute URI whose path ends with that of the resource: the NF instance or the shared data of the request, or a subscription with an identity of its own. -/
def locatesTheCreated {a : String} (x : NrfSent a) (l : String) : Bool := match Http.Uri.read l with
  | some u =>
    let tail := u.path.drop (u.path.length - 4)
    if x.opIn [.subscribe] then (tail.take 3 == ["nnrf-nfm", "v1", "subscriptions"]) && tail.length == 4 && (tail.getLast?.any (· != ""))
    else tail == ["nnrf-nfm", "v1", if x.opIn [.putProfile] then "nf-instances" else "shared-data", x.resource]
  | none => false

/-- The Location of a response 201 is the URI of what was created: `{apiRoot}/nnrf-nfm/v1/nf-instances/` and the NF instance ID for a profile, `shared-data/` and the shared data ID for shared data, `subscriptions/` and the subscription ID for a subscription. -/
abbrev createdResourceIsAtItsUri : Rule (NrfSent "URI of a created resource") where
  sources := [⟨"29.510", "6.1.3.3.3.2"⟩, ⟨"29.510", "6.1.3.4.3.1"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.putProfile, .putSharedData, .subscribe] = true ∧ x.status = 201
  demands x := ∃ l ∈ x.header "location", locatesTheCreated x l = true
  respected := { sent := nrfReply .subscribe 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-31T12:00:00Z\"}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/subscriptions/2a58bf47")] }
  broken := { sent := nrfReply .subscribe 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-31T12:00:00Z\"}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/2a58bf47")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdResourceIsAtItsUri.watch : Watch createdResourceIsAtItsUri where read := nrfMessages "URI of a created resource"

/-- The response redirects the client to another SCP. -/
def toOtherScp {a : String} (x : NrfSent a) : Bool := x.sent.facts.contains (SbiFact.redirectsTo .scp)

/-- An SCP that redirects a request of the three APIs to another SCP gives in Location the same URI, or another URI of the endpoint of the producer. -/
abbrev scpRedirectionKeepsTheProducer : Rule (NrfSent "redirection to another SCP") where
  sources := [⟨"29.510", "6.1.3.2.3.1"⟩, ⟨"29.510", "6.1.3.2.3.2"⟩, ⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.3.3.2"⟩, ⟨"29.510", "6.1.3.3.3.3"⟩, ⟨"29.510", "6.1.3.3.3.4"⟩, ⟨"29.510", "6.1.3.4.3.1"⟩,
    ⟨"29.510", "6.1.3.5.3.1"⟩, ⟨"29.510", "6.1.3.5.3.2"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩, ⟨"29.510", "6.1.3.6.3.3"⟩, ⟨"29.510", "6.1.3.6.3.4"⟩, ⟨"29.510", "6.1.5.2.2"⟩, ⟨"29.510", "6.3.4.2.2"⟩,
    ⟨"29.510", "6.3.4.3.2"⟩, ⟨"29.510", "6.4.3.2.3.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.isRequest = false ∧ x.opIn apiOps = true ∧ x.sent.sender.kind = .scp ∧ (x.status = 307 ∨ x.status = 308) ∧ toOtherScp x = true ∧ x.known "URI of the producer endpoint" ≠ []
  demands x := ∃ l ∈ x.header "location", l ∈ x.known "URI of the producer endpoint"
  respected := { sent := nrfReply .retrieveProfile 307 "" [("location", "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64")] [.redirectsTo .scp, .known "URI of the producer endpoint" "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64"] (sender := nrfScp) }
  broken := { sent := nrfReply .retrieveProfile 307 "" [("location", "https://scp2.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64")] [.redirectsTo .scp, .known "URI of the producer endpoint" "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64"] (sender := nrfScp) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpRedirectionKeepsTheProducer.watch : Watch scpRedirectionKeepsTheProducer where read := nrfMessages "redirection to another SCP"

/-! ## Errors -/

/-- The application errors of the NFManagement and AccessToken APIs, with their status codes. Of the token errors, which the attribute `error` carries, invalid_client may be 400 or 401. SHARED_DATA_NOT_CONFIGURED has 400 in the table of errors, and 404 where the table of the GET of a set of shared data names it (`errorCodes`).
From: 29.510 6.1.7.3, 29.510 6.3.6.3, 29.510 6.1.3.7.3.1 -/
def nrfErrors : List (String × List Nat) := [("SUBSCRIPTION_NOT_ALLOWED", [403]), ("SHARED_DATA_ID_UNKNOWN", [400]), ("SHARED_DATA_NOT_CONFIGURED", [400]), ("SHARED_DATA_WRITE_NOT_ALLOWED", [403]), ("INVALID_CLIENT", [400]),
  ("invalid_request", [400]), ("invalid_client", [400, 401]), ("invalid_grant", [400]), ("unauthorized_client", [400]), ("unsupported_grant_type", [400]), ("invalid_scope", [400]), ("KEY_IDENTIFICATION_FAIL", [400]), ("UNKNOWN_ISSUER", [404])]
/-- The application error of an answer: its cause, or for a token request its `error`. -/
def errorNamed {a : String} (x : NrfSent a) : Option String := match textAt x.json "cause" with
  | some c => some c
  | none => if x.opIn [.getToken] then textAt x.json "error" else none
/-- The status codes that go with this error in this answer. -/
def errorCodes {a : String} (x : NrfSent a) (e : String) : List Nat :=
  ((nrfErrors.find? (·.1 == e)).map (·.2)).getD [] ++ (if e == "SHARED_DATA_NOT_CONFIGURED" && x.opIn [.retrieveSharedDataList] then [404] else [])
def isNrfError (e : String) : Bool := nrfErrors.any (·.1 == e)

/-- An answer of the NRF to a request of the NFManagement or AccessToken API that names one of their application errors has the status code of this error (`nrfErrors`): 400 for SHARED_DATA_ID_UNKNOWN, SHARED_DATA_NOT_CONFIGURED, INVALID_CLIENT, KEY_IDENTIFICATION_FAIL and the token errors, of which invalid_client may also be 401; 403 for SUBSCRIPTION_NOT_ALLOWED and SHARED_DATA_WRITE_NOT_ALLOWED; 404 for UNKNOWN_ISSUER, and for SHARED_DATA_NOT_CONFIGURED in the answer to the GET of a set of shared data. -/
abbrev applicationErrorsHaveTheirStatus : Rule (NrfSent "status of an application error") where
  sources := [⟨"29.510", "6.1.7.3"⟩, ⟨"29.510", "6.1.3.7.3.1"⟩, ⟨"29.510", "6.3.4.2.2"⟩, ⟨"29.510", "6.3.5.2.5"⟩, ⟨"29.510", "6.3.6.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo (nfmOps ++ [.getToken, .retrieveKey]) = true ∧ (errorNamed x).any isNrfError = true
  demands x := ∀ e ∈ errorNamed x, x.status ∈ errorCodes x e
  respected := { sent := nrfReply .getToken 401 "{\"error\":\"invalid_client\"}" }
  broken := { sent := nrfReply .subscribe 400 "{\"cause\":\"SUBSCRIPTION_NOT_ALLOWED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationErrorsHaveTheirStatus.watch : Watch applicationErrorsHaveTheirStatus where read := nrfMessages "status of an application error"

/-- The causes that the tables let the NRF give in a refusal with this status code, for each operation. -/
def allowedCauses : List (List NrfOp × Nat × List String) := [([.subscribe], 403, ["SUBSCRIPTION_NOT_ALLOWED"]),
  ([.retrieveSharedData, .putSharedData, .updateSharedData, .deregisterSharedData], 400, ["SHARED_DATA_ID_UNKNOWN", "SHARED_DATA_NOT_CONFIGURED"]),
  ([.putSharedData, .updateSharedData, .deregisterSharedData], 403, ["SHARED_DATA_WRITE_NOT_ALLOWED"]), ([.retrieveSharedDataList], 404, ["SHARED_DATA_NOT_CONFIGURED"])]
def causesFor {a : String} (x : NrfSent a) : List String := allowedCauses.flatMap fun (ops, s, l) => if x.answersTo ops && x.status == s then l else []

/-- The refusal of a subscription with 403 may have the cause SUBSCRIPTION_NOT_ALLOWED; that of an operation on shared data with 400, SHARED_DATA_ID_UNKNOWN or SHARED_DATA_NOT_CONFIGURED; that of a write to shared data with 403, SHARED_DATA_WRITE_NOT_ALLOWED; that of the GET of a set of shared data with 404, SHARED_DATA_NOT_CONFIGURED (`allowedCauses`). -/
abbrev causeMayNameTheRefusal : Rule (NrfSent "cause of a refusal") where
  sources := [⟨"29.510", "6.1.3.4.3.1"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩, ⟨"29.510", "6.1.3.6.3.3"⟩, ⟨"29.510", "6.1.3.6.3.4"⟩, ⟨"29.510", "6.1.3.7.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ causesFor x ≠ []
  demands x := ∃ c ∈ causesFor x, textAt x.json "cause" = some c
  respected := { sent := nrfReply .deregisterSharedData 403 "{\"cause\":\"SHARED_DATA_WRITE_NOT_ALLOWED\"}" }
  broken := { sent := nrfReply .deregisterSharedData 403 "{\"status\":403}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeMayNameTheRefusal.watch : Watch causeMayNameTheRefusal where read := nrfMessages "cause of a refusal"

/-! ## Security -/

/-- When the access to the NFManagement API is not authorized statically, the NRF may authorize it by OAuth 2.0 with the Client Credentials grant, as authorization server. -/
abbrev oauthMayAuthorizeTheApi : Rule (NrfDecided .authorizesWithOAuth) where
  sources := [⟨"29.510", "6.1.8"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.isNot .staticAuthorization = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.staticAuthorization, false)], done := true }
  broken := { nfType := "NRF", told := [(.staticAuthorization, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oauthMayAuthorizeTheApi.watch : Watch oauthMayAuthorizeTheApi where read := nrfDecided .authorizesWithOAuth

/-- Where the access is authorized statically, OAuth 2.0 is not the means, since the text allows it only without static authorization. -/
abbrev staticAuthorizationNeedsNoOAuth : Rule (NrfDecided .authorizesWithOAuth) where
  sources := [⟨"29.510", "6.1.8"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .staticAuthorization = true
  demands x := x.done = false
  respected := { nfType := "NRF", told := [(.staticAuthorization, true)], done := false }
  broken := { nfType := "NRF", told := [(.staticAuthorization, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staticAuthorizationNeedsNoOAuth.watch : Watch staticAuthorizationNeedsNoOAuth where read := nrfDecided .authorizesWithOAuth

/-- When OAuth 2.0 is used on the NFManagement API, a consumer first obtains a token from the authorization server with the Access Token Request service of 5.4.2.2. -/
abbrev tokenIsObtainedFirst : Rule (NrfDecided .obtainsTokenFirst) where
  sources := [⟨"29.510", "6.1.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .oauthUsed = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.oauthUsed, true)], done := true }
  broken := { nfType := "AMF", told := [(.oauthUsed, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenIsObtainedFirst.watch : Watch tokenIsObtainedFirst where read := nrfDecided .obtainsTokenFirst

/-- The scopes that the NFManagement API defines: the whole API, reading the NF instances, subscribing to complete profiles, writing an NF instance, reading and writing shared data. -/
def nfmScopes : List String := ["nnrf-nfm", "nnrf-nfm:nf-instances:read", "nnrf-nfm:subscriptions:subs-complete-profile", "nnrf-nfm:nf-instance:write", "nnrf-nfm:shared-data:read", "nnrf-nfm:shared-data:write"]
/-- The scopes of a scope parameter: the pieces between spaces, or between plus signs where the form was not decoded. -/
def scopesIn (s : String) : List String := (Http.pieces ' ' (s.toList.map fun c => if c = '+' then ' ' else c) []).filter (· != "")
/-- The scopes that a token request asks for. -/
def scopesAsked {a : String} (x : NrfSent a) : List String := ((formOf x.request.body).filter (·.1 == "scope")).flatMap (scopesIn ·.2)

/-- A token request that asks for a scope of the NFManagement API names one that this API defines (`nfmScopes`). -/
abbrev nfmScopesAreTheDefinedOnes : Rule (NrfSent "scopes of NFManagement") where
  sources := [⟨"29.510", "6.1.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true ∧ (scopesAsked x).any (startsWithText · "nnrf-nfm") = true
  demands x := ∀ s ∈ scopesAsked x, startsWithText s "nnrf-nfm" = true → s ∈ nfmScopes
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nnrf-nfm:nf-instances:read" }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nnrf-nfm:subscriptions:write" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfmScopesAreTheDefinedOnes.watch : Watch nfmScopesAreTheDefinedOnes where read := nrfMessages "scopes of NFManagement"

/-! ## Features -/

/-- The features of the NRF APIs that a node supports in any case, as `supportsFeature` names them: Service-Map and Inter-Plmn-Fqdn of NFManagement. -/
def mandatoryNrfFeatures : List String := ["nnrf-nfm Service-Map", "nnrf-nfm Inter-Plmn-Fqdn"]
/-- The optional features of NFManagement. Retrieve-Key, that of AccessToken, is `keyRetrievalMayBeOffered`. -/
def optionalNrfFeatures : List String := ["nnrf-nfm Empty-Objects-Nrf-Info", "nnrf-nfm NRFSET", "nnrf-nfm Complete-Profile-Subscription", "nnrf-nfm Allowed-ruleset", "nnrf-nfm Canary-Release",
  "nnrf-nfm DNN-List-Optimization", "nnrf-nfm Shared-Data-Registration", "nnrf-nfm Shared-Data-Retrieval"]
/-- The node has to support this feature: it is mandatory; or the node is an NRF that supports registering into another NRF, for Empty-Objects-Nrf-Info; or a service instance of an NRF that supports NRFSET, for NRFSET. -/
def featureRequired (x : NrfDecided .supportsFeature) : Bool :=
  mandatoryNrfFeatures.contains x.about || (x.about == "nnrf-nfm Empty-Objects-Nrf-Info" && x.byNrf && x.is .registersInOtherNrf) || (x.about == "nnrf-nfm NRFSET" && x.byNrf && x.is .ownNrfSupportsFeature)

/-- Nodes support the mandatory features of NFManagement, Service-Map and Inter-Plmn-Fqdn; an NRF that supports registering into another NRF supports Empty-Objects-Nrf-Info; every service instance of an NRF that supports NRFSET supports it. -/
abbrev requiredNfmFeaturesAreSupported : Rule (NrfDecided .supportsFeature) where
  sources := [⟨"29.510", "6.1.9"⟩]
  strength := .must
  actors := ["NRF", "NF service consumer"]
  applies x := featureRequired x = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "nnrf-nfm Empty-Objects-Nrf-Info", told := [(.registersInOtherNrf, true)], done := true }
  broken := { nfType := "AMF", about := "nnrf-nfm Service-Map", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requiredNfmFeaturesAreSupported.watch : Watch requiredNfmFeaturesAreSupported where read := nrfDecided .supportsFeature

/-- The other features of NFManagement are optional (`optionalNrfFeatures`). -/
abbrev optionalNfmFeaturesMayBeSupported : Rule (NrfDecided .supportsFeature) where
  sources := [⟨"29.510", "6.1.9"⟩]
  strength := .may
  actors := ["NRF", "NF service consumer"]
  applies x := x.about ∈ optionalNrfFeatures
  demands x := x.done = true
  respected := { nfType := "NRF", about := "nnrf-nfm Empty-Objects-Nrf-Info", told := [(.registersInOtherNrf, true)], done := true }
  broken := { nfType := "NRF", about := "nnrf-nfm Canary-Release", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalNfmFeaturesMayBeSupported.watch : Watch optionalNfmFeaturesMayBeSupported where read := nrfDecided .supportsFeature

/-- The bitmasks of supported features known for one side, none of which has this feature. -/
def lacksNrfFeature (features : List String) (n : Nat) : Bool := !features.isEmpty && features.all fun f => !hasFeature f n
/-- The message goes between nodes of the same network. -/
def withinNetwork {a : String} (x : NrfSent a) : Bool := x.sent.sender.network != "" && x.sent.next.any fun n => n.network == x.sent.sender.network

/-- The NRF does not send, inside its PLMN, a notification with `interPlmnFqdn` to a subscriber that does not support Inter-Plmn-Fqdn, the third feature. -/
abbrev interPlmnFqdnNeedsTheFeature : Rule (NrfSent "interPlmnFqdn in a notification") where
  sources := [⟨"29.510", "6.1.9"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus] = true ∧ withinNetwork x = true ∧ lacksNrfFeature (x.known "supported features of the consumer") 3 = true
  demands x := "interPlmnFqdn" ∉ namesIn x.json
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .known "supported features of the consumer" "1"]) (sender := anNrf) (to := aConsumer) }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"interPlmnFqdn\":\"amf.example.org\"}}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .known "supported features of the consumer" "1"]) (sender := anNrf) (to := aConsumer) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interPlmnFqdnNeedsTheFeature.watch : Watch interPlmnFqdnNeedsTheFeature where read := nrfMessages "interPlmnFqdn in a notification"

/-- The attributes of DNN-List-Optimization. -/
def dnnListIds : List String := ["dnnSmfInfoListId", "dnnUpfInfoListId"]
/-- The body or the paths of a patch use one of these attributes. -/
def usesAttribute (j : Json) (names : List String) : Bool := (namesIn j).any names.contains || (patchItems j).any fun (o, p, _) => o != "remove" && names.contains (lastSegment p)

/-- A consumer whose NRF does not support DNN-List-Optimization, the eighth feature, does not use `dnnSmfInfoListId` nor `dnnUpfInfoListId` in the profile that it registers or updates. -/
abbrev dnnListIdsNeedTheFeature : Rule (NrfSent "DNN-List-Optimization without the feature") where
  sources := [⟨"29.510", "6.1.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.putProfile, .updateProfile] = true ∧ lacksNrfFeature (x.known "supported features of the producer") 8 = true
  demands x := usesAttribute x.json dnnListIds = false
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"REGISTERED\"}" (facts := [.known "supported features of the producer" "7F"]) }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SMF\",\"nfStatus\":\"REGISTERED\",\"smfInfo\":{\"sNssaiSmfInfoList\":[{\"dnnSmfInfoListId\":1}]}}" (facts := [.known "supported features of the producer" "7F"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnListIdsNeedTheFeature.watch : Watch dnnListIdsNeedTheFeature where read := nrfMessages "DNN-List-Optimization without the feature"

/-- A message by which the NRF sends profiles to a consumer: a profile read, a discovery result, a notification. -/
def sendsProfiles {a : String} (x : NrfSent a) : Bool := x.byNrf && (x.answersTo [.retrieveProfile, .discover] && x.status == 200 || x.asksFor [.notifyStatus])

/-- To a consumer that supports Shared-Data-Retrieval, the tenth feature, the profiles that the NRF sends may have identities of shared data. -/
abbrev sentProfilesMayReferToSharedData : Rule (NrfSent "shared data in profiles sent") where
  sources := [⟨"29.510", "6.1.9"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := sendsProfiles x = true ∧ (x.known "supported features of the consumer").any (hasFeature · 10) = true
  demands x := refersToSharedData x.json = true
  respected := { sent := nrfReply .retrieveProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"sharedProfileDataId\":\"4ace9d34-2c69-4f99-92d5-a73a3fe8e23b\"}" [] [.known "supported features of the consumer" "200"] }
  broken := { sent := nrfReply .retrieveProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" [] [.known "supported features of the consumer" "200"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sentProfilesMayReferToSharedData.watch : Watch sentProfilesMayReferToSharedData where read := nrfMessages "shared data in profiles sent"

/-- To a consumer known not to support Shared-Data-Retrieval, the profiles that the NRF sends have no identity of shared data, since the feature is what allows them. -/
abbrev sentProfilesNeedSharedDataRetrieval : Rule (NrfSent "shared data in profiles without the feature") where
  sources := [⟨"29.510", "6.1.9"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := sendsProfiles x = true ∧ lacksNrfFeature (x.known "supported features of the consumer") 10 = true
  demands x := refersToSharedData x.json = false
  respected := { sent := nrfReply .retrieveProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" [] [.known "supported features of the consumer" "1"] }
  broken := { sent := nrfReply .retrieveProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"sharedProfileDataId\":\"4ace9d34-2c69-4f99-92d5-a73a3fe8e23b\"}" [] [.known "supported features of the consumer" "1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sentProfilesNeedSharedDataRetrieval.watch : Watch sentProfilesNeedSharedDataRetrieval where read := nrfMessages "shared data in profiles without the feature"

end FiveG.Nrf
