import FiveG.Nrf.TokenApi

/-! The Nnrf_Bootstrapping API (29.510 6.4): the caching of its answer, the conditional GET, the redirections and the BootstrappingInfo with its links, its status and the features of the NRF.
Its method, path, media types, entity tags and errors are stated with those of the other APIs, in `Requests.lean`, `Answers.lean` and `NfmApi.lean`. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Headers -/

/-- The directives of a Cache-Control header, names in lower case. -/
def cacheDirectives (v : String) : List String := (Http.pieces ',' v.toList []).map fun d => String.ofList (Http.lower ((Http.trim d.toList).takeWhile (· != '=')))

/-- The answer of the NRF to a bootstrapping request has a Cache-Control header. -/
abbrev bootstrapAnswerShouldBeCacheable : Rule (NrfSent "cache control of bootstrapping") where
  sources := [⟨"29.510", "6.4.2.2.3"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ x.byNrf = true
  demands x := (x.header "cache-control").isSome = true
  respected := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}}}" [("cache-control", "max-age=3600")] }
  broken := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapAnswerShouldBeCacheable.watch : Watch bootstrapAnswerShouldBeCacheable where read := nrfMessages "cache control of bootstrapping"

/-- The Cache-Control header of an answer to a bootstrapping request has a max-age, the time after which the answer is stale. -/
abbrev bootstrapCacheHasAnAge : Rule (NrfSent "max-age of bootstrapping") where
  sources := [⟨"29.510", "6.4.2.2.3"⟩, ⟨"29.510", "6.4.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ (x.header "cache-control").isSome = true
  demands x := ∃ v ∈ x.header "cache-control", "max-age" ∈ cacheDirectives v
  respected := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}}}" [("cache-control", "public, max-age=3600")] }
  broken := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}}}" [("cache-control", "no-cache")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapCacheHasAnAge.watch : Watch bootstrapCacheHasAnAge where read := nrfMessages "max-age of bootstrapping"

/-- The entity tags in an If-None-Match header, without the weak mark. -/
def noneMatchTags (v : String) : List String := (Http.pieces ',' v.toList []).map fun t => String.ofList (match Http.trim t.toList with | 'W' :: '/' :: r => r | r => r)

/-- A consumer that received entity tags for the bootstrapping resource makes its next GET conditional, with an If-None-Match header that has one of these tags or more. -/
abbrev bootstrapGetShouldBeConditional : Rule (NrfSent "conditional bootstrapping") where
  sources := [⟨"29.510", "6.4.2.2.5"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.asksFor [.bootstrap] = true ∧ x.known "latest entity tag" ≠ []
  demands x := ∃ v ∈ x.header "if-none-match", (noneMatchTags v).any (x.known "latest entity tag").contains = true
  respected := { sent := nrfAsk .bootstrap (headers := [("if-none-match", "\"7\"")]) (facts := [.known "latest entity tag" "\"7\""]) }
  broken := { sent := nrfAsk .bootstrap (facts := [.known "latest entity tag" "\"7\""]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapGetShouldBeConditional.watch : Watch bootstrapGetShouldBeConditional where read := nrfMessages "conditional bootstrapping"

/-- An NRF that redirects a bootstrapping request answers 307 when the redirection is temporary and 308 when it is permanent. -/
abbrev bootstrapRedirectionTellsItsKind : Rule (NrfSent "kind of a bootstrapping redirection") where
  sources := [⟨"29.510", "6.4.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ x.byNrf = true ∧ (x.status = 307 ∨ x.status = 308) ∧ nrfSays x.told .permanentRedirection ≠ none
  demands x := x.status = (if x.is .permanentRedirection then 308 else 307)
  respected := { sent := nrfReply .bootstrap 308 "" [("cache-control", "max-age=3600"), ("location", "https://nrf2.example.com/bootstrapping")], told := [(.permanentRedirection, true)] }
  broken := { sent := nrfReply .bootstrap 307 "" [("cache-control", "max-age=3600"), ("location", "https://nrf2.example.com/bootstrapping")], told := [(.permanentRedirection, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapRedirectionTellsItsKind.watch : Watch bootstrapRedirectionTellsItsKind where read := nrfMessages "kind of a bootstrapping redirection"

/-! ## BootstrappingInfo -/

/-- The link relations of the bootstrapping information, with the end of the path of the resource that each names. -/
def bootstrapRelations : List (String × List String) := [("self", ["bootstrapping"]), ("manage", ["nnrf-nfm", "v1", "nf-instances"]), ("subscribe", ["nnrf-nfm", "v1", "subscriptions"]),
  ("discover", ["nnrf-disc", "v1", "nf-instances"]), ("authorize", ["oauth2", "token"]), ("retrieve-key", ["oauth2", "retrieve-key"])]
/-- The entries of a JSON object. -/
def entriesOf (j : Json) : List (String × Json) := match j with | .object l => l | _ => []
/-- The href of a link, read as an absolute URI. -/
def hrefOf (links : Json) (relation : String) : Option Http.Uri := ((links.values relation).head?.bind (textAt · "href")).bind Http.Uri.read
/-- The link names this resource: an absolute URI whose path ends with the path of its relation. -/
def linkFits (rel : String × Json) : Bool := match bootstrapRelations.find? (·.1 == rel.1), (textAt rel.2 "href").bind Http.Uri.read with
  | some (_, tail), some u => u.path.length ≥ tail.length && u.path.drop (u.path.length - tail.length) == tail
  | _, _ => false
/-- The apiRoot of a link: its authority and what comes before the path of its relation. -/
def linkRoot (links : Json) (relation : String) : Option (String × List String) := match hrefOf links relation, bootstrapRelations.find? (·.1 == relation) with
  | some u, some (_, tail) => some (u.authority, u.path.take (u.path.length - tail.length))
  | _, _ => none
/-- Two relations, when both are there, have the same apiRoot. -/
def sameRoot (links : Json) (a b : String) : Bool := match linkRoot links a, linkRoot links b with
  | some r, some s => r == s
  | _, _ => true

/-- The links of the bootstrapping information: a map of one link or more, each under one of the relations of the table, with an `href` that is an absolute URI of the resource of the relation: the bootstrapping resource itself, the store of NF instances and the collection of subscriptions of the NFManagement API, the NF instances of the discovery API, the token and the key endpoints. The links of management and of subscriptions share one apiRoot, and so do those of tokens and of keys. -/
abbrev bootstrapLinksNameTheResources : Rule (NrfSent "links of bootstrapping") where
  sources := [⟨"29.510", "6.4.3.2.3.1"⟩, ⟨"29.510", "6.4.6.2.2"⟩, ⟨"29.510", "6.4.6.3.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ x.status = 200
  demands x := (entriesOf ((x.json.values "_links").headD .null)).isEmpty = false ∧ (entriesOf ((x.json.values "_links").headD .null)).all linkFits = true ∧
    sameRoot ((x.json.values "_links").headD .null) "manage" "subscribe" = true ∧ sameRoot ((x.json.values "_links").headD .null) "authorize" "retrieve-key" = true
  respected := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"manage\":{\"href\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances\"},\"subscribe\":{\"href\":\"https://nrf1.example.com/nnrf-nfm/v1/subscriptions\"}}}" [("cache-control", "max-age=3600")] }
  broken := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"manage\":{\"href\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances\"},\"subscribe\":{\"href\":\"https://nrf2.example.com/nnrf-nfm/v1/subscriptions\"}}}" [("cache-control", "max-age=3600")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapLinksNameTheResources.watch : Watch bootstrapLinksNameTheResources where read := nrfMessages "links of bootstrapping"

/-- A JSON boolean. -/
def isBoolean : Json → Bool | .bool _ => true | _ => false

/-- The other attributes of the bootstrapping information are of their type: the status is OPERATIVE or NON_OPERATIVE; `nrfFeatures` is a map of one entry or more from a service to a text of features; `oauth2Required` a map of one entry or more from a service to a boolean; `nrfInstanceId` a UUID; each at most once. -/
def bootstrapAttributesOk (j : Json) : Bool :=
  j.atMostOne "status" (Json.isOneOf ["OPERATIVE", "NON_OPERATIVE"]) &&
  j.atMostOne "nrfFeatures" (fun v => !(entriesOf v).isEmpty && (entriesOf v).all fun (_, f) => f.isString) &&
  j.atMostOne "oauth2Required" (fun v => !(entriesOf v).isEmpty && (entriesOf v).all fun (_, b) => isBoolean b) &&
  j.atMostOne "nrfSetId" Json.isString && j.atMostOne "nrfInstanceId" (fun v => v.string?.any uuid.accepts)

/-- In the bootstrapping information, the status is OPERATIVE or NON_OPERATIVE; the features of the NRF and the need of OAuth 2.0 are maps of one entry or more, from a service to a text of features and to a boolean; the NRF set is a text and the NRF instance a UUID; each comes at most once. -/
abbrev bootstrapAttributesHaveTheirType : Rule (NrfSent "attributes of bootstrapping") where
  sources := [⟨"29.510", "6.4.6.2.2"⟩, ⟨"29.510", "6.4.6.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ x.status = 200
  demands x := bootstrapAttributesOk x.json = true
  respected := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}},\"status\":\"OPERATIVE\",\"oauth2Required\":{\"nnrf-disc\":true}}" [("cache-control", "max-age=3600")] }
  broken := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}},\"status\":\"DOWN\"}" [("cache-control", "max-age=3600")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapAttributesHaveTheirType.watch : Watch bootstrapAttributesHaveTheirType where read := nrfMessages "attributes of bootstrapping"

/-- The bootstrapping information may tell the status of the NRF, and the features of each of its services. -/
abbrev bootstrapMayTellStatusAndFeatures : Rule (NrfSent "status and features in bootstrapping") where
  sources := [⟨"29.510", "6.4.3.2.3.1"⟩, ⟨"29.510", "6.4.6.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ x.status = 200
  demands x := x.json.has "status" = true ∨ x.json.has "nrfFeatures" = true
  respected := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}},\"status\":\"OPERATIVE\"}" [("cache-control", "max-age=3600")] }
  broken := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}}}" [("cache-control", "max-age=3600")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapMayTellStatusAndFeatures.watch : Watch bootstrapMayTellStatusAndFeatures where read := nrfMessages "status and features in bootstrapping"

/-- The services of the NRF whose features this NRF knows it supports. -/
def featureServices {a : String} (x : NrfSent a) : List String := x.known "service of the NRF"

/-- When the bootstrapping information has the features of the NRF, it has them for every service that the NRF supports. -/
abbrev bootstrapFeaturesCoverEveryService : Rule (NrfSent "features of every service") where
  sources := [⟨"29.510", "6.4.6.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ x.status = 200 ∧ x.json.has "nrfFeatures" = true ∧ featureServices x ≠ []
  demands x := ∀ s ∈ featureServices x, ((entriesOf ((x.json.values "nrfFeatures").headD .null)).map (·.1)).contains s = true
  respected := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}},\"nrfFeatures\":{\"nnrf-nfm\":\"1f\",\"nnrf-disc\":\"3\"}}" [("cache-control", "max-age=3600")] [.known "service of the NRF" "nnrf-nfm", .known "service of the NRF" "nnrf-disc"] }
  broken := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}},\"nrfFeatures\":{\"nnrf-nfm\":\"1f\"}}" [("cache-control", "max-age=3600")] [.known "service of the NRF" "nnrf-nfm", .known "service of the NRF" "nnrf-disc"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapFeaturesCoverEveryService.watch : Watch bootstrapFeaturesCoverEveryService where read := nrfMessages "features of every service"

/-- A consumer whose bootstrapping information has no status considers the NRF operative. -/
abbrev absentStatusMeansOperative : Rule (NrfDecided .considersOperative) where
  sources := [⟨"29.510", "6.4.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .bootstrapStatusAbsent = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.bootstrapStatusAbsent, true)], done := true }
  broken := { nfType := "AMF", told := [(.bootstrapStatusAbsent, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absentStatusMeansOperative.watch : Watch absentStatusMeansOperative where read := nrfDecided .considersOperative

/-- A consumer whose bootstrapping information has no features of the NRF does not conclude from it that the NRF supports no feature. -/
abbrev absentFeaturesAreNotNone : Rule (NrfDecided .concludesNoFeature) where
  sources := [⟨"29.510", "6.4.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .nrfFeaturesAbsent = true
  demands x := x.done = false
  respected := { nfType := "AMF", told := [(.nrfFeaturesAbsent, true)], done := false }
  broken := { nfType := "AMF", told := [(.nrfFeaturesAbsent, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absentFeaturesAreNotNone.watch : Watch absentFeaturesAreNotNone where read := nrfDecided .concludesNoFeature

end FiveG.Nrf
