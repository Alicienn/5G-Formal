import FiveG.Sbi.Decisions

/-! Authorization of the access to services, security between PLMNs and client credentials assertions (29.500 6.7). -/
namespace FiveG.Sbi
open FiveG.Http (lower)

/-! ## Access tokens -/

def requesting (headers : List (String × String)) (facts : List SbiFact) (sender : SbiNode := anAmf) : SbiSent := { sender := sender, next := some aUdm, request := aGet headers, asked := facts, facts := facts }
def aPatchOf (headers : List (String × String)) : Http.Request := { aGet headers with method := "PATCH" }

/-- When OAuth 2.0 is used, the consumer puts the token received from the NRF as a Bearer token in the Authorization header of the service request. -/
abbrev tokenIsABearerToken : Rule (About "authorization") where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ x.sent.originates = true ∧ x.known "access token" ≠ [] ∧ ¬ x.is .accessTokenRequest = true
  demands x := ∃ t ∈ x.known "access token", x.value = some ("Bearer " ++ t)
  respected := { sent := requesting [("authorization", "Bearer abc")] [.known "access token" "abc"] }
  broken := { sent := requesting [("authorization", "Basic abc")] [.known "access token" "abc"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenIsABearerToken.watch : Watch tokenIsABearerToken where read := about "authorization"

/-- The request for an access token has no Authorization header; 29.510 says it again of the token request to the NRF. -/
abbrev tokenRequestHasNoAuthorization : Rule (About "authorization") where
  sources := [⟨"29.500", "6.7.3"⟩, ⟨"29.510", "6.3.3.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = true ∧ x.is .accessTokenRequest = true
  demands x := x.value = none
  respected := { sent := requesting [] [.holds .accessTokenRequest true] }
  broken := { sent := requesting [("authorization", "Basic abc")] [.holds .accessTokenRequest true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenRequestHasNoAuthorization.watch : Watch tokenRequestHasNoAuthorization where read := about "authorization"

/-- The scheme and the parameters of a challenge such as `Bearer realm="a", error="b"`. -/
def challengeIn (value : String) : String × List Parameter :=
  let scheme := value.toList.takeWhile (· != ' ')
  (String.ofList (lower scheme), (elementsOf (String.ofList (value.toList.drop scheme.length))).flatten)
def isBearerChallenge (headers : List (String × String)) : Bool := (headerIn headers "www-authenticate").any fun v => (challengeIn v).1 == "bearer"

/-- A consumer that received 401 or 403 with a WWW-Authenticate header whose scheme is Bearer does not repeat the same request without access token, or with one that has already been used. -/
abbrev refusedRequestIsNotRepeated : Rule (About "authorization") where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := ¬ x.is .accessTokenRequest = true ∧ ∃ e ∈ x.repeats, (e.status = 401 ∨ e.status = 403) ∧ isBearerChallenge e.answer = true
  demands x := x.value.isSome = true ∧ (∀ e ∈ x.repeats, x.value ≠ headerIn e.headers "authorization") ∧ ¬ x.isNot .usesNewToken = true
  respected := { sent := requesting [("authorization", "Bearer new")] [], repeats := some ⟨[("authorization", "Bearer old")], 401, [("www-authenticate", "Bearer realm=\"a\"")]⟩ }
  broken := { sent := requesting [("authorization", "Bearer old")] [], repeats := some ⟨[("authorization", "Bearer old")], 403, [("www-authenticate", "Bearer realm=\"a\"")]⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedRequestIsNotRepeated.watch : Watch refusedRequestIsNotRepeated where read := about "authorization"

/-! ## Refusals -/

def challenge {h : String} (x : About h) : String × List Parameter := challengeIn ((x.sent.header "www-authenticate").getD "")
/-- The challenge has this value for `realm`, when the operation is one with request and response. -/
def realmIsTheService {h : String} (x : About h) : Bool := !x.is .requestResponseOperation || ((valuesOf (challenge x).2 "realm").length == 1 && (x.known "API URI of the service").all fun u => valuesOf (challenge x).2 "realm" == [u])
/-- The ProblemDetails names at least one parameter in `invalidParams`. -/
def namesInvalid {h : String} (x : About h) : Bool := x.sent.response.any fun r => (r.json.values "invalidParams").any fun l => !l.items.isEmpty && l.items.all fun p => p.one "param" Json.isString
def refusing (status : Nat) (challenge body : String) (facts : List SbiFact) : SbiSent :=
  { sender := aUdm, next := some anAmf, request := aGet, response := some (aResponse status (if challenge == "" then [] else [("www-authenticate", challenge)]) body), facts := [.holds .requestResponseOperation true, .known "API URI of the service" "https://udm1.example.com/nudm-sdm/v2"] ++ facts }
def ofUdm : String := "Bearer realm=\"https://udm1.example.com/nudm-sdm/v2\""

/-- A producer that rejects a request because it has no access token, or an invalid one, answers 401 with WWW-Authenticate. The scheme is Bearer; for an operation with request and response, realm is the URI of the service; error is "invalid_token" if the request had an invalid token, and is not there if it had none. A token whose claims do not match is not judged here. -/
abbrev refusalWithoutValidToken : Rule (About "www-authenticate") where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sent.isServiceResponse = true ∧ (x.is .refusedForMissingToken = true ∨ x.is .refusedForInvalidToken = true) ∧ ¬ x.is .tokenClaimsMismatch = true
  demands x := x.sent.status = 401 ∧ (challenge x).1 = "bearer" ∧ realmIsTheService x = true ∧ valuesOf (challenge x).2 "error" = if x.is .refusedForInvalidToken = true then ["invalid_token"] else []
  respected := { sent := refusing 401 (ofUdm ++ ", error=\"invalid_token\"") "" [.holds .refusedForInvalidToken true] }
  broken := { sent := refusing 401 (ofUdm ++ ", error=\"invalid_token\"") "" [.holds .refusedForMissingToken true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalWithoutValidToken.watch : Watch refusalWithoutValidToken where read := about "www-authenticate"

/-- A producer that rejects a request because its access token does not have the required scopes answers 403 with WWW-Authenticate. The scheme is Bearer; for an operation with request and response, realm is the URI of the service; error is "insufficient_scope", and scope gives the scopes necessary to access the resource. -/
abbrev refusalForScope : Rule (About "insufficient_scope") where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sent.isServiceResponse = true ∧ x.is .refusedForMissingScope = true
  demands x := x.sent.status = 403 ∧ (challenge x).1 = "bearer" ∧ realmIsTheService x = true ∧ valuesOf (challenge x).2 "error" = ["insufficient_scope"] ∧ (valuesOf (challenge x).2 "scope").length = 1 ∧ ∀ s ∈ x.known "required scope", valuesOf (challenge x).2 "scope" = [s]
  respected := { sent := refusing 403 (ofUdm ++ ", error=\"insufficient_scope\", scope=\"nudm-sdm nudm-sdm:read\"") "" [.holds .refusedForMissingScope true, .known "required scope" "nudm-sdm nudm-sdm:read"] }
  broken := { sent := refusing 403 (ofUdm ++ ", error=\"insufficient_scope\"") "" [.holds .refusedForMissingScope true, .known "required scope" "nudm-sdm nudm-sdm:read"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalForScope.watch : Watch refusalForScope where read := about "insufficient_scope"

/-- If the access token is invalid because claims are missing, the response 401 may have a ProblemDetails with the cause ACCESS_TOKEN_CLAIM_MISSING, whose invalidParams names the missing claims. -/
abbrev missingClaimsMayBeNamed : Rule (About "www-authenticate") where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.sent.isServiceResponse = true ∧ x.is .refusedForInvalidToken = true ∧ x.is .tokenClaimsMissing = true ∧ ¬ x.is .tokenClaimsMismatch = true
  demands x := x.sent.status = 401 ∧ x.cause = some "ACCESS_TOKEN_CLAIM_MISSING" ∧ namesInvalid x = true
  respected := { sent := refusing 401 (ofUdm ++ ", error=\"invalid_token\"") "{\"cause\":\"ACCESS_TOKEN_CLAIM_MISSING\",\"invalidParams\":[{\"param\":\"scope\"}]}" [.holds .refusedForInvalidToken true, .holds .tokenClaimsMissing true] }
  broken := { sent := refusing 401 (ofUdm ++ ", error=\"invalid_token\"") "" [.holds .refusedForInvalidToken true, .holds .tokenClaimsMissing true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingClaimsMayBeNamed.watch : Watch missingClaimsMayBeNamed where read := about "www-authenticate"

/-- If the access token is invalid because claims do not match, the response 403 may have a ProblemDetails with the cause ACCESS_TOKEN_CLAIM_MISMATCH, whose invalidParams names these claims. -/
abbrev mismatchedClaimsMayBeNamed : Rule (About "www-authenticate") where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.sent.isServiceResponse = true ∧ x.is .refusedForInvalidToken = true ∧ x.is .tokenClaimsMismatch = true
  demands x := x.sent.status = 403 ∧ x.cause = some "ACCESS_TOKEN_CLAIM_MISMATCH" ∧ namesInvalid x = true
  respected := { sent := refusing 403 "" "{\"cause\":\"ACCESS_TOKEN_CLAIM_MISMATCH\",\"invalidParams\":[{\"param\":\"aud\"}]}" [.holds .refusedForInvalidToken true, .holds .tokenClaimsMismatch true] }
  broken := { sent := refusing 403 "" "" [.holds .refusedForInvalidToken true, .holds .tokenClaimsMismatch true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mismatchedClaimsMayBeNamed.watch : Watch mismatchedClaimsMayBeNamed where read := about "www-authenticate"

/-! ## Client credentials assertions -/

/-- If a client credentials assertion is used to authenticate the consumer in indirect communication, the request has it in 3gpp-Sbi-Client-Credentials. -/
abbrev assertionIsInTheRequest : Rule (About "client credentials assertions") where
  sources := [⟨"29.500", "6.7.5.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ x.is .assertionUsed = true ∧ isIndirect x.sent.facts = true
  demands x := x.sent.hasHeader "3gpp-sbi-client-credentials" = true
  respected := { sent := requesting [("3gpp-sbi-client-credentials", "a.b.c")] [.holds .assertionUsed true, .communication .indirect] }
  broken := { sent := requesting [] [.holds .assertionUsed true, .communication .indirect] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionIsInTheRequest.watch : Watch assertionIsInTheRequest where read := about "client credentials assertions"

/-- In a request to a producer for a source NF whose client credentials assertion it received, a DCCF, or an NWDAF containing MTLF, has its own assertion in 3gpp-Sbi-Client-Credentials and that of the source NF in 3gpp-Sbi-Source-NF-Client-Credentials. -/
abbrev sourceAssertionIsPassedOn : Rule (About "client credentials assertions") where
  sources := [⟨"29.500", "6.7.5.2"⟩, ⟨"29.500", "6.7.5.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ (x.nfType = "DCCF" ∨ x.nfType = "NWDAF") ∧ x.is .sourceMustBeAuthorized = true
  demands x := x.sent.hasHeader "3gpp-sbi-client-credentials" = true ∧ x.sent.hasHeader "3gpp-sbi-source-nf-client-credentials" = true
  respected := { sent := { requesting [("3gpp-sbi-client-credentials", "a.b.c"), ("3gpp-sbi-source-nf-client-credentials", "d.e.f")] [.holds .sourceMustBeAuthorized true, .holds .subscriptionAlreadyExists true] { anAmf with nfType := "DCCF" } with request := aPatchOf [("3gpp-sbi-client-credentials", "a.b.c"), ("3gpp-sbi-source-nf-client-credentials", "d.e.f")] } }
  broken := { sent := requesting [("3gpp-sbi-client-credentials", "a.b.c")] [.holds .sourceMustBeAuthorized true] { anAmf with nfType := "NWDAF" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceAssertionIsPassedOn.watch : Watch sourceAssertionIsPassedOn where read := about "client credentials assertions"

/-- The request that a DCCF sends to a producer when it already has a subscription for the data that the source NF asks for is a PATCH or a PUT, with both assertions. -/
abbrev existingSubscriptionIsUpdated : Rule (About "client credentials assertions") where
  sources := [⟨"29.500", "6.7.5.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ x.nfType = "DCCF" ∧ x.is .subscriptionAlreadyExists = true
  demands x := x.sent.hasMethod ["PATCH", "PUT"] = true ∧ x.sent.hasHeader "3gpp-sbi-client-credentials" = true ∧ x.sent.hasHeader "3gpp-sbi-source-nf-client-credentials" = true
  respected := { sent := { requesting [] [.holds .subscriptionAlreadyExists true] { anAmf with nfType := "DCCF" } with request := aPatchOf [("3gpp-sbi-client-credentials", "a.b.c"), ("3gpp-sbi-source-nf-client-credentials", "d.e.f")] } }
  broken := { sent := requesting [("3gpp-sbi-client-credentials", "a.b.c"), ("3gpp-sbi-source-nf-client-credentials", "d.e.f")] [.holds .subscriptionAlreadyExists true] { anAmf with nfType := "DCCF" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingSubscriptionIsUpdated.watch : Watch existingSubscriptionIsUpdated where read := about "client credentials assertions"

/-! ## Decisions -/

/-- Based on its local configuration, a consumer may use OAuth 2.0 for service operations with request and response semantics, and to subscribe and unsubscribe. -/
abbrev oauthMayBeUsed : Rule (Decided .usesOAuth) where
  sources := [⟨"29.500", "6.7.3"⟩, ⟨"29.531", "6.1.9"⟩, ⟨"29.531", "6.2.9"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := (x.is .requestResponseOperation = true ∨ x.is .subscribeOrUnsubscribe = true) ∧ x.is .localConfigurationAllows = true
  demands x := x.done = true
  respected := { circumstances := [(.subscribeOrUnsubscribe, true), (.localConfigurationAllows, true)], done := true }
  broken := { circumstances := [(.subscribeOrUnsubscribe, true), (.localConfigurationAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oauthMayBeUsed.watch : Watch oauthMayBeUsed where read := decided .usesOAuth

/-- For the notify operation, no OAuth 2.0 access token is used. -/
abbrev notificationsHaveNoToken : Rule (Decided .usesOAuth) where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .notifyOperation = true ∧ (¬ (x.is .requestResponseOperation = true ∨ x.is .subscribeOrUnsubscribe = true))
  demands x := x.done = false
  respected := { circumstances := [(.notifyOperation, true)], done := false }
  broken := { circumstances := [(.notifyOperation, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationsHaveNoToken.watch : Watch notificationsHaveNoToken where read := decided .usesOAuth

/-- The NRF is the authorization server that gives Bearer access tokens to the NF service consumers. -/
abbrev nrfIssuesTokens : Rule (Decided .issuesBearerTokens) where
  sources := [⟨"29.500", "6.7.3"⟩, ⟨"29.531", "6.1.9"⟩, ⟨"29.531", "6.2.9"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.nfType = "NRF" ∧ x.is .tokenRequested = true
  demands x := x.done = true
  respected := { nfType := "NRF", circumstances := [(.tokenRequested, true)], done := true }
  broken := { nfType := "NRF", circumstances := [(.tokenRequested, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfIssuesTokens.watch : Watch nrfIssuesTokens where read := decided .issuesBearerTokens

/-- An NF service that receives an access token validates it, its expiry and its scope before it gives access to the resource. -/
abbrev tokenIsValidatedFirst : Rule (Decided .validatesTokenBeforeAccess) where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .tokenReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.tokenReceived, true)], done := true }
  broken := { circumstances := [(.tokenReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenIsValidatedFirst.watch : Watch tokenIsValidatedFirst where read := decided .validatesTokenBeforeAccess

/-- For operations that do not require a specific authorization, the scope that a producer requires may be the service name. -/
abbrev serviceNameMayBeEnough : Rule (Decided .requiresServiceNameOnly) where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.isNot .operationNeedsOwnScope = true
  demands x := x.done = true
  respected := { circumstances := [(.operationNeedsOwnScope, false)], done := true }
  broken := { circumstances := [(.operationNeedsOwnScope, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceNameMayBeEnough.watch : Watch serviceNameMayBeEnough where read := decided .requiresServiceNameOnly

/-- The service name alone does not grant access to the operations that require a specific authorization. -/
abbrev serviceNameIsNotAlwaysEnough : Rule (Decided .requiresServiceNameOnly) where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .operationNeedsOwnScope = true
  demands x := x.done = false
  respected := { circumstances := [(.operationNeedsOwnScope, true)], done := false }
  broken := { circumstances := [(.operationNeedsOwnScope, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceNameIsNotAlwaysEnough.watch : Watch serviceNameIsNotAlwaysEnough where read := decided .requiresServiceNameOnly

/-- Based on its local configuration, a producer may require for an operation both the service name and the scope of the type of operation, the resource and the service. -/
abbrev operationScopeMayBeRequired : Rule (Decided .requiresServiceNameAndOperationScope) where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.is .operationNeedsOwnScope = true ∧ x.is .localConfigurationAllows = true
  demands x := x.done = true
  respected := { circumstances := [(.operationNeedsOwnScope, true), (.localConfigurationAllows, true)], done := true }
  broken := { circumstances := [(.operationNeedsOwnScope, true), (.localConfigurationAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operationScopeMayBeRequired.watch : Watch operationScopeMayBeRequired where read := decided .requiresServiceNameAndOperationScope

/-- The consumer discovers the additional scopes that a service operation might require from the authorization information that the producer registered in the NRF. -/
abbrev scopesComeFromTheProfile : Rule (Decided .findsScopesInProducerProfile) where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .moreScopesMightBeNeeded = true
  demands x := x.done = true
  respected := { circumstances := [(.moreScopesMightBeNeeded, true)], done := true }
  broken := { circumstances := [(.moreScopesMightBeNeeded, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopesComeFromTheProfile.watch : Watch scopesComeFromTheProfile where read := decided .findsScopesInProducerProfile

/-- A producer accepts or rejects a request without access token by its local configuration. -/
abbrev requestWithoutTokenIsDecided : Rule (Decided .decidesByLocalConfiguration) where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.isNot .tokenReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.tokenReceived, false)], done := true }
  broken := { circumstances := [(.tokenReceived, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestWithoutTokenIsDecided.watch : Watch requestWithoutTokenIsDecided where read := decided .decidesByLocalConfiguration

/-- After 401 or 403 with a Bearer challenge, the consumer may repeat the same request with a new OAuth 2.0 access token. -/
abbrev repeatMayHaveANewToken : Rule (Decided .repeatsWithNewToken) where
  sources := [⟨"29.500", "6.7.3"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .refusedWithBearerChallenge = true
  demands x := x.done = true
  respected := { circumstances := [(.refusedWithBearerChallenge, true)], done := true }
  broken := { circumstances := [(.refusedWithBearerChallenge, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatMayHaveANewToken.watch : Watch repeatMayHaveANewToken where read := decided .repeatsWithNewToken

/-- The messages sent across PLMNs between SEPPs follow the application layer security procedures of 33.501 13.2. -/
abbrev applicationLayerIsProtected : Rule (Decided .followsApplicationLayerSecurity) where
  sources := [⟨"29.500", "6.7.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .messageBetweenSepps = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.messageBetweenSepps, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.messageBetweenSepps, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationLayerIsProtected.watch : Watch applicationLayerIsProtected where read := decided .followsApplicationLayerSecurity

/-- According to the capabilities negotiated and the parameters exchanged between the SEPPs, the messages sent across N32 are protected with JOSE. -/
abbrev joseProtectsN32 : Rule (Decided .protectsWithJose) where
  sources := [⟨"29.500", "6.7.4.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .messageBetweenSepps = true ∧ x.is .joseNegotiated = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.messageBetweenSepps, true), (.joseNegotiated, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.messageBetweenSepps, true), (.joseNegotiated, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joseProtectsN32.watch : Watch joseProtectsN32 where read := decided .protectsWithJose

/-- With indirect communication, a client credentials assertion may be used to let the NRF or the producer authenticate the consumer. -/
abbrev assertionsMayAuthenticate : Rule (Decided .authenticatesWithAssertion) where
  sources := [⟨"29.500", "6.7.5.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .indirectCommunication = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true)], done := true }
  broken := { circumstances := [(.indirectCommunication, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionsMayAuthenticate.watch : Watch assertionsMayAuthenticate where read := decided .authenticatesWithAssertion

/-- The receiving entity verifies the client credentials assertion as 33.501 13.3.8.3 says. -/
abbrev assertionIsVerified : Rule (Decided .verifiesAssertion) where
  sources := [⟨"29.500", "6.7.5.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .assertionReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.assertionReceived, true)], done := true }
  broken := { circumstances := [(.assertionReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionIsVerified.watch : Watch assertionIsVerified where read := decided .verifiesAssertion

/-- A DCCF that already has a subscription for the data that a source NF asks for proceeds as Figure X.2-1 of 33.501 says. -/
abbrev dccfFollowsTheProcedure : Rule (Decided .followsDccfProcedure) where
  sources := [⟨"29.500", "6.7.5.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.nfType = "DCCF" ∧ x.is .subscriptionAlreadyExists = true
  demands x := x.done = true
  respected := { nfType := "DCCF", circumstances := [(.subscriptionAlreadyExists, true)], done := true }
  broken := { nfType := "DCCF", circumstances := [(.subscriptionAlreadyExists, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dccfFollowsTheProcedure.watch : Watch dccfFollowsTheProcedure where read := decided .followsDccfProcedure

/-- The request that the DCCF then sends to the producer targets the existing subscription. -/
abbrev dccfTargetsTheSubscription : Rule (Decided .targetsExistingSubscription) where
  sources := [⟨"29.500", "6.7.5.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.nfType = "DCCF" ∧ x.is .subscriptionAlreadyExists = true
  demands x := x.done = true
  respected := { nfType := "DCCF", circumstances := [(.subscriptionAlreadyExists, true)], done := true }
  broken := { nfType := "DCCF", circumstances := [(.subscriptionAlreadyExists, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dccfTargetsTheSubscription.watch : Watch dccfTargetsTheSubscription where read := decided .targetsExistingSubscription

/-- This request may modify the subscription to satisfy the requirements of the new source NF. -/
abbrev subscriptionMayBeModified : Rule (Decided .modifiesSubscriptionForSource) where
  sources := [⟨"29.500", "6.7.5.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.nfType = "DCCF" ∧ x.is .subscriptionAlreadyExists = true
  demands x := x.done = true
  respected := { nfType := "DCCF", circumstances := [(.subscriptionAlreadyExists, true), (.subscriptionFitsSource, false)], done := true }
  broken := { nfType := "DCCF", circumstances := [(.subscriptionAlreadyExists, true), (.subscriptionFitsSource, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionMayBeModified.watch : Watch subscriptionMayBeModified where read := decided .modifiesSubscriptionForSource

/-- If the subscription already satisfies the requirements of the new source NF, the request may extend its expiry time, set an attribute to its current value with PATCH, or give the same subscription information with PUT. -/
abbrev fittingSubscriptionMayBeRepeated : Rule (Decided .extendsExpiryOrRepeats) where
  sources := [⟨"29.500", "6.7.5.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.nfType = "DCCF" ∧ x.is .subscriptionAlreadyExists = true ∧ x.is .subscriptionFitsSource = true
  demands x := x.done = true
  respected := { nfType := "DCCF", circumstances := [(.subscriptionAlreadyExists, true), (.subscriptionFitsSource, true)], done := true }
  broken := { nfType := "DCCF", circumstances := [(.subscriptionAlreadyExists, true), (.subscriptionFitsSource, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fittingSubscriptionMayBeRepeated.watch : Watch fittingSubscriptionMayBeRepeated where read := decided .extendsExpiryOrRepeats

/-- The DCCF considers the source NF as authorized to access the data if the producer accepts the request, and not otherwise. -/
abbrev acceptanceAuthorizesTheSource : Rule (Decided .considersSourceAuthorized) where
  sources := [⟨"29.500", "6.7.5.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.nfType = "DCCF" ∧ (x.is .requestAccepted = true ∨ x.isNot .requestAccepted = true)
  demands x := x.done = x.is .requestAccepted
  respected := { nfType := "DCCF", circumstances := [(.requestAccepted, true)], done := true }
  broken := { nfType := "DCCF", circumstances := [(.requestAccepted, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptanceAuthorizesTheSource.watch : Watch acceptanceAuthorizesTheSource where read := decided .considersSourceAuthorized

end FiveG.Sbi
