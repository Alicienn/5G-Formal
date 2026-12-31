import FiveG.Sbi.Decisions

/-! Extensibility: feature negotiation, vendor-specific extensions and new query parameters (29.500 6.6). -/
namespace FiveG.Sbi
open FiveG.Http (lower)

/-! ## The supported features in messages -/

/-- The values of the members with one of these names, at any depth up to `fuel`. -/
def membersNamed (names : String → Bool) : (fuel : Nat) → Json → List (String × Json)
  | 0, _ => []
  | n + 1, .object l => l.flatMap fun (k, v) => (if names k then [(k, v)] else []) ++ membersNamed names n v
  | n + 1, .array l => l.flatMap (membersNamed names n)
  | _, _ => []
def bodyOf {h : String} (x : About h) : Json := (Json.read x.sent.body).getD .null
/-- The names that APIs give to the attribute of the type SupportedFeatures. -/
def isFeatureAttribute (name : String) : Bool := ["supportedFeatures", "suppFeat", "supportedFeat", "suppFeatures", "supportedFeats", "suppFeats"].contains name
/-- A value of the type SupportedFeatures: a bitmask in hexadecimal digits. -/
def featureMask (value : String) : Option Nat := if value == "" then some 0 else hexNumber value.toList
/-- The bitmasks in the attributes of the type SupportedFeatures of a body. -/
def featuresIn (body : Json) : List Nat := (membersNamed isFeatureAttribute 16 body).filterMap fun (_, v) => v.string?.bind featureMask
/-- The value of the query parameter of the type SupportedFeatures. -/
def featuresAsked (r : Http.Request) : Option Nat := match r.query with
  | some q => (FiveG.Http.pieces '&' q.toList []).findSome? fun p => if startsWith p "supported-features=" then featureMask (String.ofList (p.toList.drop 19)) else none
  | none => none
/-- The features that the client tells in its request. -/
def toldByTheClient (r : Http.Request) : Option Nat := if r.method == "GET" then featuresAsked r else (featuresIn r.json).head?
/-- The request creates the resource for which features are negotiated, or invokes the operation by which they are. -/
def negotiates {h : String} (x : About h) : Bool := x.is .createsConsumerResource && x.sent.hasMethod ["PUT", "POST"] || x.is .negotiatesFeatures
def negotiating (method query body : String) (facts : List SbiFact) : SbiSent :=
  { sender := anAmf, next := some aUdm, request := { aPost with method := method, query := if query == "" then none else some query, body := ascii body }, asked := facts, facts := facts }
def negotiated (method query body : String) (status : Nat) (answer : String) (facts : List SbiFact) : SbiSent :=
  { negotiating method query body [] with sender := aUdm, next := some anAmf, response := some (aResponse status [] answer), facts := facts }

/-- The body of a PUT or POST request that creates a resource associated to the consumer or representing it, and that of a request that invokes the custom operation or notification by which an API without resources negotiates features, has the attribute of the type SupportedFeatures with the features that the client supports. -/
abbrev clientTellsItsFeatures : Rule (About "supported features") where
  sources := [⟨"29.500", "6.6.2"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = true ∧ negotiates x = true
  demands x := (featuresIn (bodyOf x)).length = 1 ∧ ∀ f ∈ x.known "supported features of the consumer", featuresIn (bodyOf x) = (featureMask f).toList
  respected := { sent := negotiating "POST" "" "{\"supportedFeatures\":\"1A\"}" [.holds .createsConsumerResource true, .known "supported features of the consumer" "1a"] }
  broken := { sent := negotiating "POST" "" "{}" [.holds .createsConsumerResource true, .known "supported features of the consumer" "1a"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientTellsItsFeatures.watch : Watch clientTellsItsFeatures where read := about "supported features"

/-- A GET request for resources associated to the consumer may have the query parameter of the type SupportedFeatures, such as `supported-features`, with the features that the consumer supports. -/
abbrev clientMayTellThemInAQuery : Rule (About "supported features") where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ x.sent.request.method = "GET" ∧ x.is .readsConsumerResource = true ∧ ¬ x.is .negotiatesFeatures = true
  demands x := (featuresAsked x.sent.request).isSome = true
  respected := { sent := negotiating "GET" "supported-features=1A" "" [.holds .readsConsumerResource true] }
  broken := { sent := negotiating "GET" "" "" [.holds .readsConsumerResource true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientMayTellThemInAQuery.watch : Watch clientMayTellThemInAQuery where read := about "supported features"

/-- The successful response to a request in which the client told its features has the attribute of the type SupportedFeatures with those that both the client and the server support: when the request creates the resource, when it invokes the operation by which features are negotiated, and, if the API definition supports it, when it is a GET with the query parameter. -/
abbrev serverTellsTheCommonFeatures : Rule (About "supported features") where
  sources := [⟨"29.500", "6.6.2"⟩, ⟨"29.500", "6.6.4"⟩, ⟨"29.531", "6.1.8"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := 200 ≤ x.sent.status ∧ x.sent.status < 300 ∧ (toldByTheClient x.sent.request).isSome = true ∧ (negotiates x = true ∨ x.sent.request.method = "GET" ∧ x.is .apiReturnsFeatures = true)
  demands x := (featuresIn (bodyOf x)).length = 1 ∧ ∀ f ∈ x.known "supported features of the producer", featuresIn (bodyOf x) = [(featureMask f).getD 0 &&& (toldByTheClient x.sent.request).getD 0]
  respected := { sent := negotiated "POST" "" "{\"supportedFeatures\":\"1A\"}" 201 "{\"supportedFeatures\":\"12\"}" [.holds .createsConsumerResource true, .known "supported features of the producer" "16"] }
  broken := { sent := negotiated "GET" "supported-features=1A" "" 200 "{\"supportedFeatures\":\"16\"}" [.holds .apiReturnsFeatures true, .known "supported features of the producer" "16"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverTellsTheCommonFeatures.watch : Watch serverTellsTheCommonFeatures where read := about "supported features"

/-! ## Vendor-specific extensions -/

/-- A text with zeros before it, up to 6 characters. -/
def sixDigits (code : String) : String := String.ofList (List.replicate (6 - code.toList.length) '0') ++ code
def vendorMembers {h : String} (x : About h) : List String := (membersNamed (startsWith · "vendorSpecific-") 16 (bodyOf x)).map (·.1)

/-- The name of a vendor-specific member of a JSON object is "vendorSpecific-" and six digits: the private enterprise code that IANA assigned to the vendor, with zeros before it. -/
abbrev vendorDataIsNamedByItsVendor : Rule (About "vendorSpecific") where
  sources := [⟨"29.500", "6.6.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := vendorMembers x ≠ [] ∨ x.known "private enterprise code" ≠ []
  demands x := (∀ n ∈ vendorMembers x, Abnf.accepts ("vendorSpecific-" ++ exactly 6 Char.isDigit) n = true ∧ n.toList.head? = some 'v') ∧ ∀ c ∈ x.known "private enterprise code", ("vendorSpecific-" ++ sixDigits c) ∈ vendorMembers x
  respected := { sent := negotiating "POST" "" "{\"a\":{\"vendorSpecific-010415\":{}}}" [.known "private enterprise code" "10415"] }
  broken := { sent := negotiating "POST" "" "{\"a\":{\"vendorSpecific-10415\":{}}}" [.known "private enterprise code" "10415"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vendorDataIsNamedByItsVendor.watch : Watch vendorDataIsNamedByItsVendor where read := about "vendorSpecific"

/-! ## Decisions -/

/-- The version of an API is upgraded only for changes that are not backward compatible or for new mandatory features. -/
abbrev versionsChangeForAReason : Rule (Decided .upgradesApiVersion) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["3GPP specification"]
  applies x := x.isNot .nonBackwardCompatibleChange = true ∧ x.isNot .newMandatoryFeature = true
  demands x := x.done = false
  respected := { circumstances := [(.nonBackwardCompatibleChange, false), (.newMandatoryFeature, false)], done := false }
  broken := { circumstances := [(.nonBackwardCompatibleChange, false), (.newMandatoryFeature, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def versionsChangeForAReason.watch : Watch versionsChangeForAReason where read := decided .upgradesApiVersion

/-- The supported feature mechanism is used to negotiate the applicable features, separately for each API. -/
abbrev eachApiNegotiatesAlone : Rule (Decided .negotiatesPerApi) where
  sources := [⟨"29.500", "6.6.2"⟩, ⟨"29.531", "6.1.8"⟩, ⟨"29.531", "6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "3GPP specification"]
  applies x := x.is .negotiationDesired = true
  demands x := x.done = true
  respected := { circumstances := [(.negotiationDesired, true)], done := true }
  broken := { circumstances := [(.negotiationDesired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachApiNegotiatesAlone.watch : Watch eachApiNegotiatesAlone where read := decided .negotiatesPerApi

/-- In an API that defines resources, each resource identified for the negotiation, associated to the NF service consumer or representing it, has an attribute of the SupportedFeatures type. -/
abbrev resourcesTellTheFeatures : Rule (Decided .hasFeaturesAttribute) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["3GPP specification"]
  applies x := x.is .apiDefinesResources = true ∧ x.is .representsConsumer = true
  demands x := x.done = true
  respected := { circumstances := [(.apiDefinesResources, true), (.representsConsumer, true)], done := true }
  broken := { circumstances := [(.apiDefinesResources, true), (.representsConsumer, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourcesTellTheFeatures.watch : Watch resourcesTellTheFeatures where read := decided .hasFeaturesAttribute

/-- In an API without resources, the request and response bodies of a suitable custom operation or notification have an attribute of the SupportedFeatures type if feature negotiation is desired. -/
abbrev operationsTellTheFeatures : Rule (Decided .hasFeaturesInRequestAndResponse) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["3GPP specification"]
  applies x := x.isNot .apiDefinesResources = true ∧ x.is .negotiationDesired = true
  demands x := x.done = true
  respected := { circumstances := [(.apiDefinesResources, false), (.negotiationDesired, true)], done := true }
  broken := { circumstances := [(.apiDefinesResources, false), (.negotiationDesired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operationsTellTheFeatures.watch : Watch operationsTellTheFeatures where read := decided .hasFeaturesInRequestAndResponse

/-- In such an API, this attribute is preferably in the outermost data structure of a complex body. -/
abbrev featuresAreAtTheTop : Rule (Decided .putsFeaturesInOutermostStructure) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .should
  actors := ["3GPP specification"]
  applies x := x.isNot .apiDefinesResources = true ∧ x.is .negotiationDesired = true
  demands x := x.done = true
  respected := { circumstances := [(.apiDefinesResources, false), (.negotiationDesired, true)], done := true }
  broken := { circumstances := [(.apiDefinesResources, false), (.negotiationDesired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresAreAtTheTop.watch : Watch featuresAreAtTheTop where read := decided .putsFeaturesInOutermostStructure

/-- The response to a GET request leaves out the attributes and enumerated values that are relevant only to a feature that is not supported for the resource. -/
abbrev irrelevantElementsAreOmitted : Rule (Decided .omitsWhatNeedsTheFeature) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := x.is .answersGet = true ∧ x.isNot .featureSupported = true
  demands x := x.done = true
  respected := { circumstances := [(.answersGet, true), (.featureSupported, false)], done := true }
  broken := { circumstances := [(.answersGet, true), (.featureSupported, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def irrelevantElementsAreOmitted.watch : Watch irrelevantElementsAreOmitted where read := decided .omitsWhatNeedsTheFeature

/-- Attributes and enumerated values marked as related to a feature are sent, and such procedures applied, only if the feature is supported. -/
abbrev elementsOfFeaturesNeedThem : Rule (Decided .usesElementOfFeature) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .relatesToFeature = true ∧ x.isNot .featureSupported = true
  demands x := x.done = false
  respected := { circumstances := [(.relatesToFeature, true), (.featureSupported, false)], done := false }
  broken := { circumstances := [(.relatesToFeature, true), (.featureSupported, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsOfFeaturesNeedThem.watch : Watch elementsOfFeaturesNeedThem where read := decided .usesElementOfFeature

/-- Attributes marked as related to a feature are not mandatory in data structures. -/
abbrev elementsOfFeaturesAreOptional : Rule (Decided .mandatesElementOfFeature) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["3GPP specification"]
  applies x := x.is .relatesToFeature = true
  demands x := x.done = false
  respected := { circumstances := [(.relatesToFeature, true)], done := false }
  broken := { circumstances := [(.relatesToFeature, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsOfFeaturesAreOptional.watch : Watch elementsOfFeaturesAreOptional where read := decided .mandatesElementOfFeature

/-- The features negotiated for a resource apply also to its subordinate resources, to the custom operations related to them, and to the notifications of a subscription among them; those negotiated in an API without resources, to its later custom operations and notifications. -/
abbrev featuresApplyFurther : Rule (Decided .appliesNegotiatedFeatures) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .subordinateResource = true ∨ x.is .customOperationOfResource = true ∨ x.is .notificationOfSubscription = true ∨ x.is .laterOperationOfTheApi = true
  demands x := x.done = true
  respected := { circumstances := [(.subordinateResource, true)], done := true }
  broken := { circumstances := [(.subordinateResource, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresApplyFurther.watch : Watch featuresApplyFurther where read := decided .appliesNegotiatedFeatures

/-- For a default notification subscription and its notifications, the supported features are those that both the consumer, as registered in the NRF, and the producer support. -/
abbrev defaultNotificationsHaveFeatures : Rule (Decided .takesCommonFeaturesWithNrf) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .defaultNotification = true ∧ x.is .consumerFeaturesInNrf = true
  demands x := x.done = true
  respected := { circumstances := [(.defaultNotification, true), (.consumerFeaturesInNrf, true)], done := true }
  broken := { circumstances := [(.defaultNotification, true), (.consumerFeaturesInNrf, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultNotificationsHaveFeatures.watch : Watch defaultNotificationsHaveFeatures where read := decided .takesCommonFeaturesWithNrf

/-- When the API requires it, a producer that received the features of the consumer in 3gpp-Sbi-Consumer-Info may give in the notification those that both support. -/
abbrev notificationsMayTellTheFeatures : Rule (Decided .givesFeaturesInNotification) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.is .consumerInfoReceived = true ∧ x.is .apiAsksForFeaturesInNotification = true
  demands x := x.done = true
  respected := { circumstances := [(.consumerInfoReceived, true), (.apiAsksForFeaturesInNotification, true)], done := true }
  broken := { circumstances := [(.consumerInfoReceived, true), (.apiAsksForFeaturesInNotification, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationsMayTellTheFeatures.watch : Watch notificationsMayTellTheFeatures where read := decided .givesFeaturesInNotification

/-- The receiver ignores unknown attributes and values. -/
abbrev unknownElementsAreIgnored : Rule (Decided .ignoresUnknownElement) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .unknownElementReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.unknownElementReceived, true)], done := true }
  broken := { circumstances := [(.unknownElementReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownElementsAreIgnored.watch : Watch unknownElementsAreIgnored where read := decided .ignoresUnknownElement

/-- In an API without resources, client and server use only the features negotiated until a new negotiation gives another result. -/
abbrev onlyNegotiatedFeaturesAreUsed : Rule (Decided .usesFeatureNotNegotiated) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .laterOperationOfTheApi = true ∧ x.isNot .newNegotiationResult = true
  demands x := x.done = false
  respected := { circumstances := [(.laterOperationOfTheApi, true), (.newNegotiationResult, false)], done := false }
  broken := { circumstances := [(.laterOperationOfTheApi, true), (.newNegotiationResult, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyNegotiatedFeaturesAreUsed.watch : Watch onlyNegotiatedFeaturesAreUsed where read := decided .usesFeatureNotNegotiated

/-- An NF instance registers in the NRF all the features that it supports, and those that it supports as a consumer in the corresponding default notification subscription of its profile. -/
abbrev allFeaturesAreRegistered : Rule (Decided .registersAllFeatures) where
  sources := [⟨"29.500", "6.6.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .registersService = true ∨ x.is .registersDefaultSubscription = true
  demands x := x.done = true
  respected := { circumstances := [(.registersService, true)], done := true }
  broken := { circumstances := [(.registersService, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allFeaturesAreRegistered.watch : Watch allFeaturesAreRegistered where read := decided .registersAllFeatures

/-- The information elements sent on the 5GC APIs are extensible with vendor-specific data. -/
abbrev elementsAreExtensible : Rule (Decided .isExtensibleByVendors) where
  sources := [⟨"29.500", "6.6.3"⟩]
  strength := .should
  actors := ["3GPP specification"]
  applies x := x.is .definesInformationElement = true
  demands x := x.done = true
  respected := { circumstances := [(.definesInformationElement, true)], done := true }
  broken := { circumstances := [(.definesInformationElement, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsAreExtensible.watch : Watch elementsAreExtensible where read := decided .isExtensibleByVendors

/-- New query parameters may be defined after the OpenAPI freeze of the first release that has the API. -/
abbrev queryParametersMayBeAdded : Rule (Decided .definesNewQueryParameter) where
  sources := [⟨"29.500", "6.6.4"⟩]
  strength := .may
  actors := ["3GPP specification"]
  applies x := x.is .apiIsFrozen = true
  demands x := x.done = true
  respected := { circumstances := [(.apiIsFrozen, true)], done := true }
  broken := { circumstances := [(.apiIsFrozen, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def queryParametersMayBeAdded.watch : Watch queryParametersMayBeAdded where read := decided .definesNewQueryParameter

/-- A new feature is defined in the API for any query parameter added in a new version, or for new functionality that results in new query parameters. -/
abbrev newParametersHaveAFeature : Rule (Decided .definesFeatureForParameters) where
  sources := [⟨"29.500", "6.6.4"⟩]
  strength := .should
  actors := ["3GPP specification"]
  applies x := x.is .addsQueryParameter = true
  demands x := x.done = true
  respected := { circumstances := [(.addsQueryParameter, true)], done := true }
  broken := { circumstances := [(.addsQueryParameter, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newParametersHaveAFeature.watch : Watch newParametersHaveAFeature where read := decided .definesFeatureForParameters

/-- A single feature may be defined for several query parameters added in a new version. -/
abbrev oneFeatureMayCoverSeveral : Rule (Decided .definesSingleFeature) where
  sources := [⟨"29.500", "6.6.4"⟩]
  strength := .may
  actors := ["3GPP specification"]
  applies x := x.is .addsSeveralQueryParameters = true
  demands x := x.done = true
  respected := { circumstances := [(.addsSeveralQueryParameters, true)], done := true }
  broken := { circumstances := [(.addsSeveralQueryParameters, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneFeatureMayCoverSeveral.watch : Watch oneFeatureMayCoverSeveral where read := decided .definesSingleFeature

/-- Before it uses such a query parameter, the consumer determines by feature negotiation, if possible, whether the producer supports it. -/
abbrev supportIsCheckedFirst : Rule (Decided .checksSupportFirst) where
  sources := [⟨"29.500", "6.6.4"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.is .wantsNewQueryParameter = true ∧ x.is .supportCanBeKnown = true
  demands x := x.done = true
  respected := { circumstances := [(.wantsNewQueryParameter, true), (.supportCanBeKnown, true)], done := true }
  broken := { circumstances := [(.wantsNewQueryParameter, true), (.supportCanBeKnown, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportIsCheckedFirst.watch : Watch supportIsCheckedFirst where read := decided .checksSupportFirst

/-- A consumer that uses such a query parameter in a GET request without knowing whether it is supported is ready for a successful response that does not match all the parameters, and acts accordingly. -/
abbrev unfilteredResultIsExpected : Rule (Decided .isReadyForUnfilteredResult) where
  sources := [⟨"29.500", "6.6.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .usedParameterOfUnknownSupport = true
  demands x := x.done = true
  respected := { circumstances := [(.usedParameterOfUnknownSupport, true)], done := true }
  broken := { circumstances := [(.usedParameterOfUnknownSupport, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unfilteredResultIsExpected.watch : Watch unfilteredResultIsExpected where read := decided .isReadyForUnfilteredResult

/-- The consumer may use the features returned in the response to determine which query parameters the producer does not support. -/
abbrev returnedFeaturesMayBeUsed : Rule (Decided .derivesUnsupportedParameters) where
  sources := [⟨"29.500", "6.6.4"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .usedParameterOfUnknownSupport = true ∧ x.is .featuresReturned = true
  demands x := x.done = true
  respected := { circumstances := [(.usedParameterOfUnknownSupport, true), (.featuresReturned, true)], done := true }
  broken := { circumstances := [(.usedParameterOfUnknownSupport, true), (.featuresReturned, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnedFeaturesMayBeUsed.watch : Watch returnedFeaturesMayBeUsed where read := decided .derivesUnsupportedParameters

/-- When a query parameter is added in a new version of an API, it is checked that it causes no backward compatibility problem with producers of an earlier version. -/
abbrev newParametersAreChecked : Rule (Decided .checksBackwardCompatibility) where
  sources := [⟨"29.500", "6.6.4"⟩]
  strength := .must
  actors := ["3GPP specification"]
  applies x := x.is .addsQueryParameter = true
  demands x := x.done = true
  respected := { circumstances := [(.addsQueryParameter, true)], done := true }
  broken := { circumstances := [(.addsQueryParameter, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newParametersAreChecked.watch : Watch newParametersAreChecked where read := decided .checksBackwardCompatibility

/-- A query parameter that would cause such a problem is not used without prior knowledge that the producer supports it. -/
abbrev breakingParametersNeedKnownSupport : Rule (Decided .usesParameterAnyway) where
  sources := [⟨"29.500", "6.6.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .parameterBreaksOldProducers = true ∧ x.isNot .supportKnown = true
  demands x := x.done = false
  respected := { circumstances := [(.parameterBreaksOldProducers, true), (.supportKnown, false)], done := false }
  broken := { circumstances := [(.parameterBreaksOldProducers, true), (.supportKnown, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def breakingParametersNeedKnownSupport.watch : Watch breakingParametersNeedKnownSupport where read := decided .usesParameterAnyway

end FiveG.Sbi
