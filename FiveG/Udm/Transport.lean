import FiveG.Udm.Service
import FiveG.Udm.Errors
import FiveG.Nssf.Api
import FiveG.Nrf.BootstrapApi
import FiveG.Nrf.TokenApi
import FiveG.Nrf.NfmApi

/-! How the messages of Nudm_SubscriberDataManagement are carried: media types, caching and conditional requests, what the service leaves to the common clauses, the data structures that are supported, and who may use the service (29.503 6.1.1, 6.1.2, 6.1.6.1, 6.1.7, 6.1.9). -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

open FiveG.Nssf (mediaTypeOf)

/-! ## Media types -/

/-- The media type of a body: a merge patch for the request to change a subscription, Problem Details for an error, JSON for all else. -/
def sdmMediaType {a : String} (x : AmfSent a) : String := if x.isRequest && x.request.method == "PATCH" then "application/merge-patch+json" else if 400 ≤ x.status then "application/problem+json" else "application/json"
def sdmContentTypes : List String := ["application/json", "application/problem+json", "application/merge-patch+json"]

/-- A body in the messages of the service is JSON with the Content-Type `application/json`; Problem Details have `application/problem+json`, and the request to change a subscription, a JSON merge patch, has `application/merge-patch+json`. -/
abbrev sdmBodiesHaveTheirMediaType : Rule (AmfSent "sdm bodies have their media type") where
  sources := [⟨"29.503", "6.1.2.2.2"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := (opIn x).isSome && x.byNf && !x.sent.body.isEmpty
  demands x := (x.header "content-type").map mediaTypeOf == some (sdmMediaType x) && (Json.read x.sent.body).isSome
  respected := { sent := sdmAsk .modifySubscription "{\"expires\":\"2026-05-01T10:00:00Z\"}" }
  broken := { sent := sdmAsk .modifySubscription "{\"expires\":\"2026-05-01T10:00:00Z\"}" (headers := [("content-type", "application/json")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmBodiesHaveTheirMediaType.watch : Watch sdmBodiesHaveTheirMediaType where read := amfMessages "sdm bodies have their media type"

/-- The UDM and its consumers support JSON, Problem Details and JSON merge patches (`sdmContentTypes`). `about`: the content type. -/
abbrev sdmContentTypesAreSupported : Rule (AmfDeed "sdm content types are supported") where
  sources := [⟨"29.503", "6.1.2.2.2"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == "supports a content type" && sdmContentTypes.contains x.about
  demands x := x.done
  respected := { nfType := "UDM", deed := "supports a content type", about := "application/merge-patch+json", done := true }
  broken := { nfType := "UDM", deed := "supports a content type", about := "application/merge-patch+json", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmContentTypesAreSupported.watch : Watch sdmContentTypesAreSupported where read := amfDeeds "sdm content types are supported"

/-! ## Caching and conditional requests -/

/-- The readings whose answers can be cached: all but those of the contexts in an AMF, an SMF and an SMSF. The OpenAPI file has the headers for caching for each of them; the tables have them for some only.
From: 29.503 6.1.2.2.3, 29.503 6.1.3 -/
def cacheableReadings : List SdmOp := [.getNssai, .getAmData, .getSmfSelection, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .translateId, .getTraceData, .getSharedDataSet, .getGroupIds, .getLcsPrivacy, .getLcsMo, .getEcrData, .getV2x, .getLcsBca, .getSharedData, .getProse, .getMbs, .getUserConsent, .getMultipleIds, .getTimeSync, .getLcsSubscription, .getRanging, .getA2x, .getRangingPrivacy]
/-- It is a reading that succeeded, and that can be cached. -/
def canBeCached {a : String} (x : AmfSent a) : Bool := grants x cacheableReadings && x.byNf
/-- The items between the commas of a header. -/
def itemsOfHeader (v : String) : List String := (Http.pieces ',' v.toList []).map fun t => String.ofList (Http.trim t.toList)
def readsIfChanged {a : String} (x : AmfSent a) : Bool := (x.header "if-none-match").isSome || (x.header "if-modified-since").isSome

/-- The answer to a reading that can be cached should have a Cache-Control header (`cacheableReadings`). One that cannot be cached, such as the context in SMSF data, is excepted. -/
abbrev readingsShouldHaveCacheControl : Rule (AmfSent "readings should have cache control") where
  sources := [⟨"29.503", "6.1.2.2.3"⟩]
  strength := .should
  actors := ["UDM"]
  applies x := canBeCached x
  demands x := (x.header "cache-control").isSome
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  broken := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readingsShouldHaveCacheControl.watch : Watch readingsShouldHaveCacheControl where read := amfMessages "readings should have cache control"

/-- A Cache-Control header in an answer of the service has a `max-age` with a number of seconds, after which the answer is stale. -/
abbrev cacheControlHasAMaxAge : Rule (AmfSent "cache control has a max age") where
  sources := [⟨"29.503", "6.1.2.2.3"⟩, ⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩,
    ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && x.succeeds && (x.header "cache-control").isSome
  demands x := (x.header "cache-control").any fun v => (itemsOfHeader v).any fun i => match cut '=' i with | [n, s] => sameText n "max-age" && charsIn Char.isDigit 1 20 s.toList | _ => false
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  broken := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "no-cache"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cacheControlHasAMaxAge.watch : Watch cacheControlHasAMaxAge where read := amfMessages "cache control has a max age"

/-- The policy of the operator can configure the `max-age` of the answers. -/
abbrev maxAgeIsSetByTheOperator : Rule (AmfDeed "max age is set by the operator") where
  sources := [⟨"29.503", "6.1.2.2.3"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.nfType == "UDM" && x.deed == "lets the policy of the operator configure the max-age of the answers"
  demands x := x.done
  respected := { nfType := "UDM", deed := "lets the policy of the operator configure the max-age of the answers", done := true }
  broken := { nfType := "UDM", deed := "lets the policy of the operator configure the max-age of the answers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maxAgeIsSetByTheOperator.watch : Watch maxAgeIsSetByTheOperator where read := amfDeeds "max age is set by the operator"

/-- The answer to a reading that can be cached should have an ETag header. -/
abbrev readingsShouldHaveAnEntityTag : Rule (AmfSent "readings should have an entity tag") where
  sources := [⟨"29.503", "6.1.2.2.4"⟩]
  strength := .should
  actors := ["UDM"]
  applies x := canBeCached x
  demands x := (x.header "etag").isSome
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  broken := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readingsShouldHaveAnEntityTag.watch : Watch readingsShouldHaveAnEntityTag where read := amfMessages "readings should have an entity tag"

/-- The ETag header of an answer of the service is a strong validator: it does not have the mark of a weak one. -/
abbrev sdmEntityTagIsStrong : Rule (AmfSent "sdm entity tag is strong") where
  sources := [⟨"29.503", "6.1.2.2.4"⟩, ⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩,
    ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && (x.header "etag").isSome
  demands x := (x.header "etag").any Nrf.isStrongTag
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  broken := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT"), ("etag", "W/\"7\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmEntityTagIsStrong.watch : Watch sdmEntityTagIsStrong where read := amfMessages "sdm entity tag is strong"

/-- The UDM makes the entity tag of an answer itself, so that a later request can match it with the representation of the resource that is stored in the UDM or in a cache. -/
abbrev entityTagIsMadeByTheUdm : Rule (AmfDeed "entity tag is made by the udm") where
  sources := [⟨"29.503", "6.1.2.2.4"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.nfType == "UDM" && x.deed == "generates the entity tag of an answer itself, so that it can be matched later with a stored representation of the resource" && x.holds ["the answer has an ETag header"]
  demands x := x.done
  respected := { nfType := "UDM", deed := "generates the entity tag of an answer itself, so that it can be matched later with a stored representation of the resource", told := [("the answer has an ETag header", true)], done := true }
  broken := { nfType := "UDM", deed := "generates the entity tag of an answer itself, so that it can be matched later with a stored representation of the resource", told := [("the answer has an ETag header", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entityTagIsMadeByTheUdm.watch : Watch entityTagIsMadeByTheUdm where read := amfDeeds "entity tag is made by the udm"

/-- The answer to a reading that can be cached should have a Last-Modified header. -/
abbrev readingsShouldTellTheirLastChange : Rule (AmfSent "readings should tell their last change") where
  sources := [⟨"29.503", "6.1.2.2.6"⟩]
  strength := .should
  actors := ["UDM"]
  applies x := canBeCached x
  demands x := (x.header "last-modified").isSome
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  broken := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("etag", "\"7\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readingsShouldTellTheirLastChange.watch : Watch readingsShouldTellTheirLastChange where read := amfMessages "readings should tell their last change"

/-- The Last-Modified header of an answer gives the time at which the resource changed last. `known`: this time, as the header writes it. -/
abbrev lastChangeIsTold : Rule (AmfSent "last change is told") where
  sources := [⟨"29.503", "6.1.2.2.6"⟩, ⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩,
    ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && (x.header "last-modified").isSome && !(x.known "time of the last change of the resource").isEmpty
  demands x := (x.known "time of the last change of the resource").any fun t => x.header "last-modified" == some t
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) (facts := [.known "time of the last change of the resource" "Sun, 04 Aug 2019 08:49:37 GMT"]) }
  broken := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) (facts := [.known "time of the last change of the resource" "Sun, 04 Aug 2019 08:49:38 GMT"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastChangeIsTold.watch : Watch lastChangeIsTold where read := amfMessages "last change is told"

/-- An answer that has an ETag or a Last-Modified header should have both. -/
abbrev bothValidatorsShouldCome : Rule (AmfSent "both validators should come") where
  sources := [⟨"29.503", "6.1.2.2.8"⟩]
  strength := .should
  actors := ["UDM"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && x.succeeds && ((x.header "etag").isSome || (x.header "last-modified").isSome)
  demands x := (x.header "etag").isSome && (x.header "last-modified").isSome
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  broken := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (headers := [("cache-control", "max-age=3600"), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothValidatorsShouldCome.watch : Watch bothValidatorsShouldCome where read := amfMessages "both validators should come"

/-- A consumer may make a reading conditional with an If-None-Match header. -/
abbrev readingMayDependOnTheEntityTag : Rule (AmfSent "reading may depend on the entity tag") where
  sources := [⟨"29.503", "6.1.2.2.5"⟩, ⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩,
    ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := asksFor x cacheableReadings && x.byNf && x.is "the consumer has an answer of an earlier reading of this resource"
  demands x := (x.header "if-none-match").isSome
  respected := { sent := sdmAsk .getNssai (headers := [("if-none-match", "\"7\"")]), told := [("the consumer has an answer of an earlier reading of this resource", true)] }
  broken := { sent := sdmAsk .getNssai, told := [("the consumer has an answer of an earlier reading of this resource", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readingMayDependOnTheEntityTag.watch : Watch readingMayDependOnTheEntityTag where read := amfMessages "reading may depend on the entity tag"

/-- The If-None-Match header of a reading has one or more entity tags that earlier answers gave for the same resource. `known`: these tags. -/
abbrev entityTagsAreThoseReceived : Rule (AmfSent "entity tags are those received") where
  sources := [⟨"29.503", "6.1.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && (opIn x).isSome && x.byNf && (x.header "if-none-match").isSome && !(x.known "entity tag received before for this resource").isEmpty
  demands x := (x.header "if-none-match").any fun v => v != "" && (itemsOfHeader v).all (x.known "entity tag received before for this resource").contains
  respected := { sent := sdmAsk .getNssai (headers := [("if-none-match", "\"7\"")]) (facts := [.known "entity tag received before for this resource" "\"7\""]) }
  broken := { sent := sdmAsk .getNssai (headers := [("if-none-match", "\"8\"")]) (facts := [.known "entity tag received before for this resource" "\"7\""]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entityTagsAreThoseReceived.watch : Watch entityTagsAreThoseReceived where read := amfMessages "entity tags are those received"

/-- A consumer may make a reading conditional with an If-Modified-Since header. -/
abbrev readingMayDependOnTheLastChange : Rule (AmfSent "reading may depend on the last change") where
  sources := [⟨"29.503", "6.1.2.2.7"⟩, ⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩,
    ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := asksFor x cacheableReadings && x.byNf && x.is "the consumer has an answer of an earlier reading of this resource"
  demands x := (x.header "if-modified-since").isSome
  respected := { sent := sdmAsk .getNssai (headers := [("if-none-match", "\"7\""), ("if-modified-since", "Sun, 04 Aug 2019 08:49:37 GMT")]), told := [("the consumer has an answer of an earlier reading of this resource", true)] }
  broken := { sent := sdmAsk .getNssai, told := [("the consumer has an answer of an earlier reading of this resource", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readingMayDependOnTheLastChange.watch : Watch readingMayDependOnTheLastChange where read := amfMessages "reading may depend on the last change"

/-- When the UDM gave an ETag header with a resource, a conditional request for this resource has an If-None-Match header, be there an If-Modified-Since header or not. -/
abbrev entityTagIsPreferred : Rule (AmfSent "entity tag is preferred") where
  sources := [⟨"29.503", "6.1.2.2.8"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && (opIn x).isSome && x.byNf && readsIfChanged x && x.follows.any fun t => t.request.path == x.request.path && t.response.any fun r => (headerIn r.headers "etag").isSome
  demands x := (x.header "if-none-match").isSome
  respected := { sent := sdmAsk .getNssai (headers := [("if-none-match", "\"7\"")]), follows := some (sdmTurn .getNssai "" 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  broken := { sent := sdmAsk .getNssai (headers := [("if-modified-since", "Sun, 04 Aug 2019 08:49:37 GMT")]), follows := some (sdmTurn .getNssai "" 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" [("cache-control", "max-age=3600"), ("etag", "\"7\""), ("last-modified", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entityTagIsPreferred.watch : Watch entityTagIsPreferred where read := amfMessages "entity tag is preferred"

/-! ## Data structures and common clauses -/

/-- The clauses to which the service sends: the structure of the URIs and their root (29.501 4.4.1), HTTP/2 (29.500 5), its transport (29.500 5.3), the standard headers (29.500 5.2.2), the custom headers (29.500 5.2.3), errors (29.500 5.2.4), protocol errors (29.500 5.2.7), and the OpenAPI file (29.503 A.2). -/
def sdmCommonClauses : List String := ["29.501 4.4.1", "29.500 5", "29.500 5.3", "29.500 5.2.2", "29.500 5.2.3", "29.500 5.2.4", "29.500 5.2.7", "29.503 A.2"]

/-- The UDM and its consumers use this API as the clauses say to which it sends (`sdmCommonClauses`): the structure of the URIs and `{apiRoot}`, HTTP/2 and its transport, the standard and the custom headers, errors and protocol errors, and the OpenAPI file for the messages and their bodies. `about`: the clause. -/
abbrev sdmApiFollowsTheCommonClauses : Rule (AmfDeed "sdm api follows the common clauses") where
  sources := [⟨"29.503", "6.1.1"⟩, ⟨"29.503", "6.1.2.1"⟩, ⟨"29.503", "6.1.2.2.1"⟩, ⟨"29.503", "6.1.2.3.1"⟩, ⟨"29.503", "6.1.7.1"⟩, ⟨"29.503", "6.1.7.2"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == "follows a common clause" && sdmCommonClauses.contains x.about
  demands x := x.done
  respected := { nfType := "UDM", deed := "follows a common clause", about := "29.500 5", done := true }
  broken := { nfType := "UDM", deed := "follows a common clause", about := "29.500 5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmApiFollowsTheCommonClauses.watch : Watch sdmApiFollowsTheCommonClauses where read := amfDeeds "sdm api follows the common clauses"

/-- The Nudm_SDM service is offered and used through the Nudm_SDM API. -/
abbrev sdmServiceUsesItsApi : Rule (AmfDeed "sdm service uses its api") where
  sources := [⟨"29.503", "6.1.1"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == "uses the Nudm_SDM API for the Nudm_SDM service"
  demands x := x.done
  respected := { nfType := "UDM", deed := "uses the Nudm_SDM API for the Nudm_SDM service", done := true }
  broken := { nfType := "UDM", deed := "uses the Nudm_SDM API for the Nudm_SDM service", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmServiceUsesItsApi.watch : Watch sdmServiceUsesItsApi where read := amfDeeds "sdm service uses its api"

/-- What the table of an operation has for the body of the request, which is `request`, or of a status code: the types of `sdmBodies`, a RedirectResponse for a notification that is redirected, and Problem Details for each error code of `sdmFailures`. -/
def inSdmTables (o : SdmOp) (type message : String) : Bool :=
  sdmBodies.any (fun (p, s, l) => p == o && (if s == 0 then "request" else toString s) == message && l.any fun t => (namesIn t).contains type) ||
  (o.isCallback && type == "RedirectResponse" && ["307", "308"].contains message) || (type == "ProblemDetails" && sdmFailures.any fun f => f.ops.contains o && toString f.status == message)

/-- The UDM and its consumers support the data structures that the tables give for the request and for each status code of each operation, errors included, and for the redirection of a notification (`sdmBodies`, `inSdmTables`). `about`: the operation; `known`: the type, and `request` or the status code. -/
abbrev sdmDataStructuresAreSupported : Rule (AmfDeed "sdm data structures are supported") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩,
    ⟨"29.503", "6.1.6.1"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == "supports a data structure in an operation" && (SdmOp.ofName x.about).any fun o => (x.knows "type").any fun t => (x.knows "message").any fun m => inSdmTables o t m
  demands x := x.done
  respected := { nfType := "UDM", deed := "supports a data structure in an operation", about := "retrieve the slices", known := [("type", "ProblemDetails"), ("message", "404")], done := true }
  broken := { nfType := "UDM", deed := "supports a data structure in an operation", about := "retrieve the slices", known := [("type", "ProblemDetails"), ("message", "404")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmDataStructuresAreSupported.watch : Watch sdmDataStructuresAreSupported where read := amfDeeds "sdm data structures are supported"

/-- The variables in the URIs of the resources, with the operations that have them.
From: 29.503 6.1.1, 29.503 6.1.3, 29.503 6.1.5 -/
def sdmVariables : List (String × List SdmOp) := [("apiRoot", SdmOp.all.filter (!·.isCallback)), ("apiVersion", SdmOp.all.filter (!·.isCallback)),
  ("supi", [.getNssai, .getAmData, .updateSor, .getSmfSelection, .getContextInSmf, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .ackSor, .getTraceData, .getContextInSmsf, .ackUpu, .ackSnssais, .ackCag, .getLcsMo, .getEcrData, .getContextInAmf, .getV2x, .getLcsBca, .getProse, .getMbs, .getUserConsent, .getTimeSync, .getLcsSubscription, .getRanging, .getA2x]),
  ("ueId", [.getLcsPrivacy, .getRangingPrivacy, .translateId, .subscribe, .unsubscribe, .modifySubscription]), ("subscriptionId", [.unsubscribe, .modifySubscription, .unsubscribeShared, .modifyShared]), ("sharedDataId", [.getSharedData]),
  ("callbackReference", [.notifyChange]), ("dataRestorationCallbackUri", [.notifyRestoration])]

/-- The UDM and its consumers support the variables in the URI of each resource, and in the URIs of the notifications (`sdmVariables`). `about`: the operation; `known`: the variable. -/
abbrev sdmVariablesAreSupported : Rule (AmfDeed "sdm variables are supported") where
  sources := [⟨"29.503", "6.1.3.2.2"⟩, ⟨"29.503", "6.1.3.3.2"⟩, ⟨"29.503", "6.1.3.4.2"⟩, ⟨"29.503", "6.1.3.5.2"⟩, ⟨"29.503", "6.1.3.6.2"⟩, ⟨"29.503", "6.1.3.7.2"⟩, ⟨"29.503", "6.1.3.8.2"⟩,
    ⟨"29.503", "6.1.3.9.2"⟩, ⟨"29.503", "6.1.3.10.2"⟩, ⟨"29.503", "6.1.3.11.2"⟩, ⟨"29.503", "6.1.3.12.2"⟩, ⟨"29.503", "6.1.3.13.2"⟩, ⟨"29.503", "6.1.3.14.2"⟩, ⟨"29.503", "6.1.3.15.2"⟩,
    ⟨"29.503", "6.1.3.16.2"⟩, ⟨"29.503", "6.1.3.17.2"⟩, ⟨"29.503", "6.1.3.18.2"⟩, ⟨"29.503", "6.1.3.19.2"⟩, ⟨"29.503", "6.1.3.20.2"⟩, ⟨"29.503", "6.1.3.21.2"⟩, ⟨"29.503", "6.1.3.22.2"⟩,
    ⟨"29.503", "6.1.3.23.2"⟩, ⟨"29.503", "6.1.3.24.2"⟩, ⟨"29.503", "6.1.3.25.2"⟩, ⟨"29.503", "6.1.3.26.2"⟩, ⟨"29.503", "6.1.3.27.2"⟩, ⟨"29.503", "6.1.3.28.2"⟩, ⟨"29.503", "6.1.3.29.2"⟩,
    ⟨"29.503", "6.1.3.30.2"⟩, ⟨"29.503", "6.1.3.31.2"⟩, ⟨"29.503", "6.1.3.32.2"⟩, ⟨"29.503", "6.1.3.33.2"⟩, ⟨"29.503", "6.1.3.34.2"⟩, ⟨"29.503", "6.1.3.36.2"⟩, ⟨"29.503", "6.1.3.37.2"⟩,
    ⟨"29.503", "6.1.3.38.2"⟩, ⟨"29.503", "6.1.3.39.2"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == "supports a variable in the URI of an operation" && sdmVariables.any fun (v, l) => x.knows "variable" == [v] && l.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "UDM", deed := "supports a variable in the URI of an operation", about := "end a subscription", known := [("variable", "subscriptionId")], done := true }
  broken := { nfType := "UDM", deed := "supports a variable in the URI of an operation", about := "end a subscription", known := [("variable", "subscriptionId")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmVariablesAreSupported.watch : Watch sdmVariablesAreSupported where read := amfDeeds "sdm variables are supported"

/-- A data type that the service takes from another specification than 29.571, or from another service of 29.503, is the one of the place that the table names (`sdmTypesFromElsewhere`). `about`: the type; `known`: the specification, with the clause of the other service. -/
abbrev sdmTypesComeFromTheirSpecification : Rule (AmfDeed "sdm types come from their specification") where
  sources := [⟨"29.503", "6.1.6.1"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == "takes a data type from a specification" && x.done && sdmTypesFromElsewhere.any (·.1 == x.about) && !(x.knows "specification").isEmpty
  demands x := (x.knows "specification").all fun s => sdmTypesFromElsewhere.any fun (t, p, _) => t == x.about && p == s
  respected := { nfType := "UDM", deed := "takes a data type from a specification", about := "SorMac", known := [("specification", "29.509")], done := true }
  broken := { nfType := "UDM", deed := "takes a data type from a specification", about := "SorMac", known := [("specification", "29.571")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmTypesComeFromTheirSpecification.watch : Watch sdmTypesComeFromTheirSpecification where read := amfDeeds "sdm types come from their specification"

/-! ## Security -/

/-- Access to the service may be authorized with OAuth 2.0, as the local configuration says, with the client credentials grant and with the NRF as the authorization server. -/
abbrev sdmAccessMayBeAuthorized : Rule (AmfDeed "sdm access may be authorized") where
  sources := [⟨"29.503", "6.1.9"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == "authorizes the access to the service with OAuth 2.0, client credentials and the NRF as authorization server"
  demands x := x.done
  respected := { nfType := "UDM", deed := "authorizes the access to the service with OAuth 2.0, client credentials and the NRF as authorization server", done := true }
  broken := { nfType := "UDM", deed := "authorizes the access to the service with OAuth 2.0, client credentials and the NRF as authorization server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmAccessMayBeAuthorized.watch : Watch sdmAccessMayBeAuthorized where read := amfDeeds "sdm access may be authorized"

/-- How OAuth 2.0 is used for this service, if it is. -/
def sdmOauthDuties : List UdmDuty := [
  ⟨[], "uses the client credentials grant", [["OAuth 2.0 authorization is used"]]⟩, ⟨[], "takes the NRF as authorization server", [["OAuth 2.0 authorization is used"]]⟩,
  ⟨[], "obtains an access token with the Access Token Request service of 29.510 5.4.2.2 before it uses the service", [["OAuth 2.0 authorization is used"]]⟩]

/-- When OAuth 2.0 authorizes the access, the grant is that of the client credentials, the authorization server is the NRF, and a consumer obtains an access token from it with the Access Token Request service of 29.510 5.4.2.2 before it uses the service (`sdmOauthDuties`). -/
abbrev sdmOauthIsUsedAsSaid : Rule (AmfDeed "sdm oauth is used as said") where
  sources := [⟨"29.503", "6.1.9"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := dueIn sdmOauthDuties x
  demands x := x.done
  respected := { nfType := "AMF", deed := "obtains an access token with the Access Token Request service of 29.510 5.4.2.2 before it uses the service", told := [("OAuth 2.0 authorization is used", true)], done := true }
  broken := { nfType := "AMF", deed := "obtains an access token with the Access Token Request service of 29.510 5.4.2.2 before it uses the service", told := [("OAuth 2.0 authorization is used", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmOauthIsUsedAsSaid.watch : Watch sdmOauthIsUsedAsSaid where read := amfDeeds "sdm oauth is used as said"

/-- The scopes of the API, with the operations to which each gives access: the first one to all. The one for the LCS subscription data is in the OpenAPI file only. The time synchronization data have none of their own.
From: 29.503 6.1.9 -/
def sdmScopes : List (String × List SdmOp) := [
  ("nudm-sdm", SdmOp.all.filter (!·.isCallback)), ("nudm-sdm:multi-data-sets:read", [.getDataSets]), ("nudm-sdm:nssai:read", [.getNssai]),
  ("nudm-sdm:ue-context-in-amf-data:read", [.getContextInAmf]), ("nudm-sdm:am-data:read", [.getAmData]), ("nudm-sdm:ecr-data:read", [.getEcrData]),
  ("nudm-sdm:smf-select-data:read", [.getSmfSelection]), ("nudm-sdm:ue-context-in-smf-data:read", [.getContextInSmf]), ("nudm-sdm:ue-context-in-smsf-data:read", [.getContextInSmsf]),
  ("nudm-sdm:trace-data:read", [.getTraceData]), ("nudm-sdm:sm-data:read", [.getSmData]), ("nudm-sdm:sms-data:read", [.getSmsData]), ("nudm-sdm:sms-mng-data:read", [.getSmsManagement]),
  ("nudm-sdm:lcs-privacy-data:read", [.getLcsPrivacy]), ("nudm-sdm:lcs-mo-data:read", [.getLcsMo]), ("nudm-sdm:lcs-subscription-data:read", [.getLcsSubscription]),
  ("nudm-sdm:lcs-bca-data:read", [.getLcsBca]), ("nudm-sdm:v2x-data:read", [.getV2x]), ("nudm-sdm:prose-data:read", [.getProse]), ("nudm-sdm:5mbs-data:read", [.getMbs]),
  ("nudm-sdm:uc-data:read", [.getUserConsent]), ("nudm-sdm:sdm-subscriptions:create", [.subscribe]), ("nudm-sdm:sdm-subscriptions:modify", [.unsubscribe, .modifySubscription]),
  ("nudm-sdm:id-translation-result:read", [.translateId]), ("nudm-sdm:sor-ack:write", [.ackSor]), ("nudm-sdm:upu-ack:write", [.ackUpu]), ("nudm-sdm:subscribed-nssais-ack:write", [.ackSnssais]),
  ("nudm-sdm:cag-ack:write", [.ackCag]), ("nudm-sdm:update-sor:invoke", [.updateSor]), ("nudm-sdm:shared-data:read", [.getSharedDataSet, .getSharedData]),
  ("nudm-sdm:shared-data-subscriptions:create", [.subscribeShared]), ("nudm-sdm:shared-data-subscriptions:modify", [.unsubscribeShared, .modifyShared]),
  ("nudm-sdm:group-identifiers:read", [.getGroupIds]), ("nudm-sdm:multiple-identifiers:read", [.getMultipleIds]), ("nudm-sdm:ranging-slpos-data:read", [.getRanging]),
  ("nudm-sdm:a2x-data:read", [.getA2x]), ("nudm-sdm:rangingsl-privacy-data:read", [.getRangingPrivacy])]
def sdmScopeCovers (scope op : String) : Bool := sdmScopes.any fun (s, l) => s == scope && l.any (·.name == op)
def isSdmScope (s : String) : Bool := Nrf.startsWithText s "nudm-sdm"

/-- A token request that asks for a scope of this API names one that the API defines (`sdmScopes`). -/
abbrev sdmScopesAreTheDefinedOnes : Rule (Nrf.NrfSent "sdm scopes are the defined ones") where
  sources := [⟨"29.503", "6.1.9"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.asksFor [.getToken] && (Nrf.scopesAsked x).any isSdmScope
  demands x := (Nrf.scopesAsked x).all fun s => !isSdmScope s || sdmScopes.any (·.1 == s)
  respected := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm:nssai:read" }
  broken := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm:nssai:write" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmScopesAreTheDefinedOnes.watch : Watch sdmScopesAreTheDefinedOnes where read := Nrf.nrfMessages "sdm scopes are the defined ones"

/-- A scope of the API gives access to its operations (`sdmScopes`): `nudm-sdm` to the whole API, each other one to the reading, the creation, the change or the other operation that its name says. `about`: the operation; `known`: the only scope of the token. -/
abbrev sdmScopeGivesItsOperations : Rule (AmfDeed "sdm scope gives its operations") where
  sources := [⟨"29.503", "6.1.9"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.deed == "takes the scope of a token as enough for an operation" && (x.knows "scope").any (sdmScopeCovers · x.about)
  demands x := x.done
  respected := { nfType := "UDM", deed := "takes the scope of a token as enough for an operation", about := "retrieve the slices", known := [("scope", "nudm-sdm:nssai:read")], done := true }
  broken := { nfType := "UDM", deed := "takes the scope of a token as enough for an operation", about := "retrieve the slices", known := [("scope", "nudm-sdm")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmScopeGivesItsOperations.watch : Watch sdmScopeGivesItsOperations where read := amfDeeds "sdm scope gives its operations"

/-- A scope of the API gives no access to an operation of this service that is not one of its own (`sdmScopes`). -/
abbrev sdmScopeGivesNothingElse : Rule (AmfDeed "sdm scope gives nothing else") where
  sources := [⟨"29.503", "6.1.9"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.deed == "takes the scope of a token as enough for an operation" && (SdmOp.ofName x.about).isSome && (x.knows "scope").any (fun s => sdmScopes.any (·.1 == s)) && (x.knows "scope").all (!sdmScopeCovers · x.about)
  demands x := x.done == false
  respected := { nfType := "UDM", deed := "takes the scope of a token as enough for an operation", about := "retrieve the slices", known := [("scope", "nudm-sdm:am-data:read")], done := false }
  broken := { nfType := "UDM", deed := "takes the scope of a token as enough for an operation", about := "retrieve the slices", known := [("scope", "nudm-sdm:am-data:read")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmScopeGivesNothingElse.watch : Watch sdmScopeGivesNothingElse where read := amfDeeds "sdm scope gives nothing else"

/-! ## The subjects -/

def sdmMediaTypesSubject : Subject where
  title := "5G UDM subscriber data: media types"
  members := [⟨sdmBodiesHaveTheirMediaType.watch⟩, ⟨sdmContentTypesAreSupported.watch⟩]
  scenario := courseOfAmfMessage 1 sdmBodiesHaveTheirMediaType.respected ++ courseOfAmfDeed 2 sdmContentTypesAreSupported.respected
  together := Or.inr (by decide +kernel)

def sdmCachingSubject : Subject where
  title := "5G UDM subscriber data: caching and conditional requests"
  members := [⟨readingsShouldHaveCacheControl.watch⟩, ⟨cacheControlHasAMaxAge.watch⟩, ⟨maxAgeIsSetByTheOperator.watch⟩, ⟨readingsShouldHaveAnEntityTag.watch⟩, ⟨sdmEntityTagIsStrong.watch⟩,
    ⟨entityTagIsMadeByTheUdm.watch⟩, ⟨readingsShouldTellTheirLastChange.watch⟩, ⟨lastChangeIsTold.watch⟩, ⟨bothValidatorsShouldCome.watch⟩, ⟨readingMayDependOnTheEntityTag.watch⟩,
    ⟨entityTagsAreThoseReceived.watch⟩, ⟨readingMayDependOnTheLastChange.watch⟩, ⟨entityTagIsPreferred.watch⟩]
  scenario := courseOfAmfMessage 1 readingsShouldHaveCacheControl.respected ++ courseOfAmfMessage 2 cacheControlHasAMaxAge.respected ++ courseOfAmfDeed 3 maxAgeIsSetByTheOperator.respected ++
    courseOfAmfMessage 4 readingsShouldHaveAnEntityTag.respected ++ courseOfAmfMessage 5 sdmEntityTagIsStrong.respected ++ courseOfAmfDeed 6 entityTagIsMadeByTheUdm.respected ++
    courseOfAmfMessage 7 readingsShouldTellTheirLastChange.respected ++ courseOfAmfMessage 8 lastChangeIsTold.respected ++ courseOfAmfMessage 9 bothValidatorsShouldCome.respected ++
    courseOfAmfMessage 10 readingMayDependOnTheEntityTag.respected ++ courseOfAmfMessage 11 entityTagsAreThoseReceived.respected ++
    courseOfAmfMessage 12 readingMayDependOnTheLastChange.respected ++ courseOfAmfMessage 13 entityTagIsPreferred.respected
  together := Or.inr (by decide +kernel)

def sdmStructuresSubject : Subject where
  title := "5G UDM subscriber data: data structures and common clauses"
  members := [⟨sdmApiFollowsTheCommonClauses.watch⟩, ⟨sdmServiceUsesItsApi.watch⟩, ⟨sdmDataStructuresAreSupported.watch⟩, ⟨sdmVariablesAreSupported.watch⟩, ⟨sdmTypesComeFromTheirSpecification.watch⟩]
  scenario := courseOfAmfDeed 1 sdmApiFollowsTheCommonClauses.respected ++ courseOfAmfDeed 2 sdmServiceUsesItsApi.respected ++ courseOfAmfDeed 3 sdmDataStructuresAreSupported.respected ++
    courseOfAmfDeed 4 sdmVariablesAreSupported.respected ++ courseOfAmfDeed 5 sdmTypesComeFromTheirSpecification.respected
  together := Or.inr (by decide +kernel)

def sdmSecuritySubject : Subject where
  title := "5G UDM subscriber data: security"
  members := [⟨sdmAccessMayBeAuthorized.watch⟩, ⟨sdmOauthIsUsedAsSaid.watch⟩, ⟨sdmScopesAreTheDefinedOnes.watch⟩, ⟨sdmScopeGivesItsOperations.watch⟩, ⟨sdmScopeGivesNothingElse.watch⟩]
  scenario := courseOfAmfDeed 1 sdmAccessMayBeAuthorized.respected ++ courseOfAmfDeed 2 sdmOauthIsUsedAsSaid.respected ++ Nrf.nrfCourseOfMessage 3 sdmScopesAreTheDefinedOnes.respected ++
    courseOfAmfDeed 4 sdmScopeGivesItsOperations.respected ++ courseOfAmfDeed 5 sdmScopeGivesNothingElse.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
