import FiveG.Sbi.IndirectAnswers

/-! Authorization of service access with indirect communication (29.500 6.10.11, 6.10.12.4). -/
namespace FiveG.Sbi

/-! ## Decisions -/

/-- The authorization of service access with indirect communication follows 33.501 13.4.1.3: 13.4.1.3.2 with delegated discovery, 13.4.1.3.1 without it. -/
abbrev authorizationFollows33501 : Rule (Decided .followsIndirectAuthorization) where
  sources := [⟨"29.500", "6.10.11.1"⟩, ⟨"29.500", "6.10.11.2.1"⟩, ⟨"29.500", "6.10.11.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .indirectCommunication = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true)], done := true }
  broken := { circumstances := [(.indirectCommunication, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizationFollows33501.watch : Watch authorizationFollows33501 where read := decided .followsIndirectAuthorization

/-- A consumer that received in a previous service response an access token that is valid for the new request includes it in the Authorization header. -/
abbrev validTokenIsReused : Rule (Decided .includesTokenOfEarlierResponse) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.is .delegatedDiscovery = true ∧ x.is .validTokenAvailable = true
  demands x := x.done = true
  respected := { circumstances := [(.delegatedDiscovery, true), (.validTokenAvailable, true)], done := true }
  broken := { circumstances := [(.delegatedDiscovery, true), (.validTokenAvailable, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validTokenIsReused.watch : Watch validTokenIsReused where read := decided .includesTokenOfEarlierResponse

/-- An access token received in a previous service response is valid for a new request if its scope matches, or at least its service-level scope; if its audience matches; if the NF set ID, S-NSSAI, NSI and PLMN ID that it contains match; and if it has not expired. Otherwise it is not. -/
abbrev tokenValidityIsDefined : Rule (Decided .takesTokenAsValid) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := (x.is .scopeMatches = true ∨ x.isNot .scopeMatches = true) ∧ (x.is .scopeMatches = true ∨ x.is .serviceScopeMatches = true ∨ x.isNot .serviceScopeMatches = true) ∧ (x.is .audienceMatches = true ∨ x.isNot .audienceMatches = true) ∧ (x.is .restrictionsMatch = true ∨ x.isNot .restrictionsMatch = true) ∧ (x.is .tokenExpired = true ∨ x.isNot .tokenExpired = true)
  demands x := x.done = ((x.is .scopeMatches || x.is .serviceScopeMatches) && x.is .audienceMatches && x.is .restrictionsMatch && !x.is .tokenExpired)
  respected := { circumstances := [(.scopeMatches, false), (.serviceScopeMatches, true), (.audienceMatches, true), (.restrictionsMatch, true), (.tokenExpired, false)], done := true }
  broken := { circumstances := [(.scopeMatches, false), (.serviceScopeMatches, true), (.audienceMatches, true), (.restrictionsMatch, true), (.tokenExpired, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenValidityIsDefined.watch : Watch tokenValidityIsDefined where read := decided .takesTokenAsValid

/-- An SCP uses 3gpp-Sbi-Access-Scope to determine the scope required to authorize the request. -/
abbrev scopeHeaderGivesTheScope : Rule (Decided .determinesScopeByHeader) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .accessScopeReceived = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.accessScopeReceived, true)], done := true }
  broken := { kind := .scp, circumstances := [(.accessScopeReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopeHeaderGivesTheScope.watch : Watch scopeHeaderGivesTheScope where read := decided .determinesScopeByHeader

/-- An SCP may also use the scopes that the producer requires, by its NF profile, to determine the scope required. -/
abbrev producerProfileMayGiveTheScope : Rule (Decided .determinesScopeByProducerProfile) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .accessScopeReceived = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.accessScopeReceived, true)], done := true }
  broken := { kind := .scp, circumstances := [(.accessScopeReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerProfileMayGiveTheScope.watch : Watch producerProfileMayGiveTheScope where read := decided .determinesScopeByProducerProfile

/-- An SCP that needs a new access token may request it for the scopes that are both in 3gpp-Sbi-Access-Scope and expected by the producer. -/
abbrev scopesMayBeIntersected : Rule (Decided .requestsIntersectionOfScopes) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .accessScopeReceived = true ∧ x.is .newTokenRequired = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.accessScopeReceived, true), (.newTokenRequired, true)], done := true }
  broken := { kind := .scp, circumstances := [(.accessScopeReceived, true), (.newTokenRequired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopesMayBeIntersected.watch : Watch scopesMayBeIntersected where read := decided .requestsIntersectionOfScopes

/-- An SCP that received 3gpp-Sbi-Other-Access-Scopes may add these scopes to those that it requests from the NRF. -/
abbrev otherScopesMayBeRequested : Rule (Decided .requestsOtherScopes) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .otherScopesReceived = true ∧ x.is .newTokenRequired = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.otherScopesReceived, true), (.newTokenRequired, true)], done := true }
  broken := { kind := .scp, circumstances := [(.otherScopesReceived, true), (.newTokenRequired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherScopesMayBeRequested.watch : Watch otherScopesMayBeRequested where read := decided .requestsOtherScopes

/-- An SCP reuses the access token of the request if this has no 3gpp-Sbi-Access-Scope, and a cached one that matches the request. -/
abbrev availableTokenIsReused : Rule (Decided .reusesAvailableToken) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ (x.is .tokenReceived = true ∧ x.isNot .accessScopeReceived = true ∨ x.is .matchingTokenCached = true)
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.tokenReceived, true), (.accessScopeReceived, false)], done := true }
  broken := { kind := .scp, circumstances := [(.tokenReceived, true), (.accessScopeReceived, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableTokenIsReused.watch : Watch availableTokenIsReused where read := decided .reusesAvailableToken

/-- If the access token of the request matches only a part of the scopes in 3gpp-Sbi-Access-Scope, the SCP considers its scope valid if the producer, by its NF profile, requires no scope that the token does not grant. -/
abbrev partialTokenMaySuffice : Rule (Decided .takesPartialTokenAsValid) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .tokenReceived = true ∧ x.is .tokenHasPartOfScopes = true ∧ x.isNot .producerRequiresMissingScope = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.tokenReceived, true), (.tokenHasPartOfScopes, true), (.producerRequiresMissingScope, false)], done := true }
  broken := { kind := .scp, circumstances := [(.tokenReceived, true), (.tokenHasPartOfScopes, true), (.producerRequiresMissingScope, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialTokenMaySuffice.watch : Watch partialTokenMaySuffice where read := decided .takesPartialTokenAsValid

/-- If the access token of the request matches only a part of the scopes in 3gpp-Sbi-Access-Scope and the producer requires a scope that it does not grant, the SCP requests a new access token. -/
abbrev missingScopeNeedsANewToken : Rule (Decided .requestsTokenForRequest) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .tokenReceived = true ∧ x.is .tokenHasPartOfScopes = true ∧ x.is .producerRequiresMissingScope = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.tokenReceived, true), (.tokenHasPartOfScopes, true), (.producerRequiresMissingScope, true)], done := true }
  broken := { kind := .scp, circumstances := [(.tokenReceived, true), (.tokenHasPartOfScopes, true), (.producerRequiresMissingScope, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingScopeNeedsANewToken.watch : Watch missingScopeNeedsANewToken where read := decided .requestsTokenForRequest

/-- With delegated discovery between PLMNs, the SCP at the target PLMN is responsible for requesting an access token for a service request that came from the source PLMN without one. -/
abbrev targetScpRequestsTheToken : Rule (Decided .requestsTokenForRequest) where
  sources := [⟨"29.500", "6.10.12.4.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .inTargetPlmn = true ∧ x.is .betweenPlmns = true ∧ x.is .delegatedDiscovery = true ∧ x.isNot .tokenReceived = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.inTargetPlmn, true), (.betweenPlmns, true), (.delegatedDiscovery, true), (.tokenReceived, false)], done := true }
  broken := { kind := .scp, circumstances := [(.inTargetPlmn, true), (.betweenPlmns, true), (.delegatedDiscovery, true), (.tokenReceived, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetScpRequestsTheToken.watch : Watch targetScpRequestsTheToken where read := decided .requestsTokenForRequest

/-- An NRF that may not grant a token for all the scopes requested, by the profile of the producer, grants one restricted to the allowed scope, unless the request cannot be authorized for other reasons. -/
abbrev nrfGrantsWhatIsAllowed : Rule (Decided .grantsTokenForAllowedScopes) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := x.nfType = "NRF" ∧ x.is .someScopesNotAllowed = true ∧ x.isNot .notAuthorizedOtherwise = true
  demands x := x.done = true
  respected := { nfType := "NRF", circumstances := [(.someScopesNotAllowed, true), (.notAuthorizedOtherwise, false)], done := true }
  broken := { nfType := "NRF", circumstances := [(.someScopesNotAllowed, true), (.notAuthorizedOtherwise, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfGrantsWhatIsAllowed.watch : Watch nrfGrantsWhatIsAllowed where read := decided .grantsTokenForAllowedScopes

/-- An NRF that grants an access token restricted to the allowed scope indicates this scope in the scope parameter of the Access Token Response. -/
abbrev allowedScopeIsIndicated : Rule (Decided .indicatesAllowedScope) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.nfType = "NRF" ∧ x.is .grantsRestrictedToken = true
  demands x := x.done = true
  respected := { nfType := "NRF", circumstances := [(.grantsRestrictedToken, true)], done := true }
  broken := { nfType := "NRF", circumstances := [(.grantsRestrictedToken, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedScopeIsIndicated.watch : Watch allowedScopeIsIndicated where read := decided .indicatesAllowedScope

/-- If a scope of 3gpp-Sbi-Other-Access-Scopes is not granted, the SCP does not fail the service request for that, as long as all the scopes that the request requires are authorized. -/
abbrev otherScopesAreNotNeeded : Rule (Decided .failsForOtherScope) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .otherScopeNotGranted = true ∧ x.is .requiredScopesGranted = true
  demands x := x.done = false
  respected := { kind := .scp, circumstances := [(.otherScopeNotGranted, true), (.requiredScopesGranted, true)], done := false }
  broken := { kind := .scp, circumstances := [(.otherScopeNotGranted, true), (.requiredScopesGranted, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherScopesAreNotNeeded.watch : Watch otherScopesAreNotNeeded where read := decided .failsForOtherScope

/-- A consumer stores the access token that it receives in a service response, and uses it in later service requests. -/
abbrev returnedTokenIsKept : Rule (Decided .storesTokenOfResponse) where
  sources := [⟨"29.500", "6.10.11.2.1"⟩, ⟨"29.500", "6.10.11.2.2A"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.is .accessTokenHeaderReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.accessTokenHeaderReceived, true)], done := true }
  broken := { circumstances := [(.accessTokenHeaderReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnedTokenIsKept.watch : Watch returnedTokenIsKept where read := decided .storesTokenOfResponse

/-- When the producer refuses a request with 401 or 403 and a Bearer challenge, the SCP forwards the response to the consumer if it had sent the access token of the consumer. If it had sent a token of its own, it forwards the response unless it repeats the request, and also when the repeated request fails. If it had sent no token, it forwards the response unless it repeats the request. -/
abbrev refusalIsForwarded : Rule (Decided .forwardsTheRefusal) where
  sources := [⟨"29.500", "6.10.11.2.3"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ (x.status = 401 ∨ x.status = 403) ∧ x.is .refusedWithBearerChallenge = true ∧ (x.is .sentTokenOfConsumer = true ∨ x.is .sentOwnToken = true ∧ x.isNot .repeatsTheRequest = true ∨ x.is .sentOwnToken = true ∧ x.is .repeatFailed = true ∨ x.is .sentNoToken = true ∧ x.isNot .repeatsTheRequest = true)
  demands x := x.done = true
  respected := { kind := .scp, status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentTokenOfConsumer, true)], done := true }
  broken := { kind := .scp, status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentTokenOfConsumer, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalIsForwarded.watch : Watch refusalIsForwarded where read := decided .forwardsTheRefusal

/-- A consumer that receives from the SCP the refusal of a request sent with its access token deletes this token. -/
abbrev refusedTokenIsDeleted : Rule (Decided .deletesRefusedToken) where
  sources := [⟨"29.500", "6.10.11.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ (x.status = 401 ∨ x.status = 403) ∧ x.is .refusedWithBearerChallenge = true ∧ x.is .sentTokenOfConsumer = true
  demands x := x.done = true
  respected := { status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentTokenOfConsumer, true)], done := true }
  broken := { status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentTokenOfConsumer, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedTokenIsDeleted.watch : Watch refusedTokenIsDeleted where read := decided .deletesRefusedToken

/-- A consumer whose access token was refused may repeat the request without access token, or with another one. -/
abbrev consumerMayRepeatOtherwise : Rule (Decided .repeatsWithoutTheToken) where
  sources := [⟨"29.500", "6.10.11.2.3"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ (x.status = 401 ∨ x.status = 403) ∧ x.is .refusedWithBearerChallenge = true ∧ x.is .sentTokenOfConsumer = true
  demands x := x.done = true
  respected := { status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentTokenOfConsumer, true)], done := true }
  broken := { status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentTokenOfConsumer, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerMayRepeatOtherwise.watch : Watch consumerMayRepeatOtherwise where read := decided .repeatsWithoutTheToken

/-- An SCP whose request with a cached access token, or one obtained from the NRF, was refused does not repeat it with this token. -/
abbrev refusedTokenIsNotSentAgain : Rule (Decided .repeatsWithTheSameToken) where
  sources := [⟨"29.500", "6.10.11.2.3"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ (x.status = 401 ∨ x.status = 403) ∧ x.is .refusedWithBearerChallenge = true ∧ x.is .sentOwnToken = true
  demands x := x.done = false
  respected := { kind := .scp, status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentOwnToken, true)], done := false }
  broken := { kind := .scp, status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentOwnToken, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedTokenIsNotSentAgain.watch : Watch refusedTokenIsNotSentAgain where read := decided .repeatsWithTheSameToken

/-- An SCP whose request with an access token of its own was refused may repeat it with a new access token. -/
abbrev scpMayTryANewToken : Rule (Decided .repeatsWithTokenOfNrf) where
  sources := [⟨"29.500", "6.10.11.2.3"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ (x.status = 401 ∨ x.status = 403) ∧ x.is .refusedWithBearerChallenge = true ∧ x.is .sentOwnToken = true
  demands x := x.done = true
  respected := { kind := .scp, status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentOwnToken, true)], done := true }
  broken := { kind := .scp, status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentOwnToken, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayTryANewToken.watch : Watch scpMayTryANewToken where read := decided .repeatsWithTokenOfNrf

/-- An SCP whose request without access token was refused requests one from the NRF and repeats the request. -/
abbrev scpFetchesTheMissingToken : Rule (Decided .repeatsWithTokenOfNrf) where
  sources := [⟨"29.500", "6.10.11.2.3"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ (x.status = 401 ∨ x.status = 403) ∧ x.is .refusedWithBearerChallenge = true ∧ x.is .sentNoToken = true ∧ x.isNot .sentOwnToken = true
  demands x := x.done = true
  respected := { kind := .scp, status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentNoToken, true), (.sentOwnToken, false)], done := true }
  broken := { kind := .scp, status := 401, circumstances := [(.refusedWithBearerChallenge, true), (.sentNoToken, true), (.sentOwnToken, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpFetchesTheMissingToken.watch : Watch scpFetchesTheMissingToken where read := decided .repeatsWithTokenOfNrf

/-- A consumer or an SCP that requests a new access token after a refusal considers the error information received. -/
abbrev errorGuidesTheNewToken : Rule (Decided .considersErrorInformation) where
  sources := [⟨"29.500", "6.10.11.2.3"⟩]
  strength := .should
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .requestsNewToken = true
  demands x := x.done = true
  respected := { circumstances := [(.requestsNewToken, true)], done := true }
  broken := { circumstances := [(.requestsNewToken, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorGuidesTheNewToken.watch : Watch errorGuidesTheNewToken where read := decided .considersErrorInformation

/-- Without delegated discovery, if the SCP may select or reselect the NF instance of the producer, the consumer includes an access token valid for any instance that the SCP may take: valid for the target NF type and the NF set, and not specific to one instance. -/
abbrev tokenIsForTheWholeSet : Rule (Decided .includesTokenForAnyInstance) where
  sources := [⟨"29.500", "6.10.11.3"⟩, ⟨"29.500", "6.10.12.4.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.isNot .delegatedDiscovery = true ∧ x.is .reselectionMayApply = true ∧ x.is .sendsServiceRequest = true
  demands x := x.done = true
  respected := { circumstances := [(.delegatedDiscovery, false), (.reselectionMayApply, true), (.sendsServiceRequest, true)], done := true }
  broken := { circumstances := [(.delegatedDiscovery, false), (.reselectionMayApply, true), (.sendsServiceRequest, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenIsForTheWholeSet.watch : Watch tokenIsForTheWholeSet where read := decided .includesTokenForAnyInstance

/-- Between PLMNs without delegated discovery, if the SCP in the target PLMN may select or reselect the instance and the consumer included no access token, the SCP at the source PLMN includes one that is valid for the target NF type and the NF set, and not specific to one instance. -/
abbrev sourceScpAddsTheToken : Rule (Decided .includesTokenForAnyInstance) where
  sources := [⟨"29.500", "6.10.12.4.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.isNot .delegatedDiscovery = true ∧ x.is .betweenPlmns = true ∧ x.is .reselectionMayApply = true ∧ x.isNot .inTargetPlmn = true ∧ x.isNot .tokenReceived = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.delegatedDiscovery, false), (.betweenPlmns, true), (.reselectionMayApply, true), (.inTargetPlmn, false), (.tokenReceived, false)], done := true }
  broken := { kind := .scp, circumstances := [(.delegatedDiscovery, false), (.betweenPlmns, true), (.reselectionMayApply, true), (.inTargetPlmn, false), (.tokenReceived, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceScpAddsTheToken.watch : Watch sourceScpAddsTheToken where read := decided .includesTokenForAnyInstance

end FiveG.Sbi
