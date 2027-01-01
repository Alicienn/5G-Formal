import FiveG.Eir.Node

/-! What the nodes around the 5G-EIR do beside the content of their messages: the service and its use by the AMF, what the API leaves to other clauses, its features and its security (29.511 5, 6.1). -/
namespace FiveG.Eir
open FiveG.Sbi

/-- A 5G-EIR offers the service N5g-eir_EquipmentIdentityCheck, which tells whether a PEI is on the prohibited list. -/
abbrev eirOffersItsService : Rule (EirDecided .offersService) where
  sources := [⟨"29.511", "5.1"⟩, ⟨"29.511", "5.2.1"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := x.byEir = true ∧ x.about = "N5g-eir_EquipmentIdentityCheck"
  demands x := x.done = true
  respected := { nfType := "5G_EIR", about := "N5g-eir_EquipmentIdentityCheck", done := true }
  broken := { nfType := "5G_EIR", about := "N5g-eir_EquipmentIdentityCheck", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirOffersItsService.watch : Watch eirOffersItsService where read := eirDecided .offersService

/-- The procedures in which a consumer checks a PEI with the operation CheckEquipmentIdentity, as `usesOperation` names them: the ME identity check of 23.502 4.7. -/
def eirProcedures : List String := ["ME identity check"]

/-- In the ME identity check, the consumer such as the AMF checks the PEI, and whether the subscriber may use the equipment, with the operation CheckEquipmentIdentity, a GET of the status of the equipment. -/
abbrev identityCheckUsesTheOperation : Rule (EirDecided .usesOperation) where
  sources := [⟨"29.511", "5.2.1"⟩, ⟨"29.511", "5.2.2.2.1"⟩, ⟨"29.511", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byEir = false ∧ x.about ∈ eirProcedures ∧ x.is .needsIt = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "ME identity check", told := [(.needsIt, true)], done := true }
  broken := { nfType := "AMF", about := "ME identity check", told := [(.needsIt, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityCheckUsesTheOperation.watch : Watch identityCheckUsesTheOperation where read := eirDecided .usesOperation

/-- In the initial registration, once the PEI is obtained from the UE, the AMF may check it with a 5G-EIR, as its operator chooses. -/
abbrev amfMayCheckAtRegistration : Rule (EirDecided .checksPei) where
  sources := [⟨"29.511", "5.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.kind = .nf ∧ x.nfType = "AMF" ∧ x.is .initialRegistration = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.initialRegistration, true)], done := true }
  broken := { nfType := "AMF", told := [(.initialRegistration, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayCheckAtRegistration.watch : Watch amfMayCheckAtRegistration where read := eirDecided .checksPei

/-- When it receives the answer of the 5G-EIR, the consumer such as the AMF looks at the status of the equipment and at the problem given, and decides from them what it does next, such as a Registration Reject for a PEI unknown or prohibited. -/
abbrev consumerReadsTheAnswer : Rule (EirDecided .readsTheAnswer) where
  sources := [⟨"29.511", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byEir = false ∧ x.is .answerReceived = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.answerReceived, true)], done := true }
  broken := { nfType := "AMF", told := [(.answerReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerReadsTheAnswer.watch : Watch consumerReadsTheAnswer where read := eirDecided .readsTheAnswer

/-- The clauses to which the API sends, as `followsClause` names them: structure of the URIs (29.501 4.4.1), HTTP/2 (29.500 5) and its transport (29.500 5.3), standard headers (29.500 5.2.2), custom headers (29.500 5.2.3), JSON (29.500 5.4), error handling (29.500 5.2.4), protocol errors (29.500 5.2.7), negotiation of features (29.500 6.6), the OpenAPI file of annex A (29.511 A), the security of service based interfaces (33.501 13, 29.500 6.7.3), and, for the AMF, the mapping of the answers to 5GMM causes (29.524 4.5.2). -/
def eirCommonClauses : List String := ["29.501 4.4.1", "29.500 5", "29.500 5.3", "29.500 5.2.2", "29.500 5.2.3", "29.500 5.4", "29.500 5.2.4", "29.500 5.2.7", "29.500 6.6", "29.511 A", "33.501 13", "29.500 6.7.3"]

/-- The nodes of the API of the 5G-EIR follow the clauses to which it sends (`eirCommonClauses`): the structure of URIs, HTTP/2 and its transport, the standard and custom headers, JSON, the handling of errors and of protocol errors, the negotiation of features, the OpenAPI file, and the security of service based interfaces. The AMF maps the answers of the 5G-EIR to 5GMM causes as 29.524 4.5.2 says. -/
abbrev eirCommonClausesAreFollowed : Rule (EirDecided .followsClause) where
  sources := [⟨"29.511", "6.1.1"⟩, ⟨"29.511", "6.1.2.1"⟩, ⟨"29.511", "6.1.2.2.1"⟩, ⟨"29.511", "6.1.2.2.2"⟩, ⟨"29.511", "6.1.2.3.1"⟩, ⟨"29.511", "6.1.5.1"⟩, ⟨"29.511", "6.1.5.2"⟩, ⟨"29.511", "6.1.6"⟩,
    ⟨"29.511", "6.1.7.1"⟩]
  strength := .must
  actors := ["NF service consumer", "5G-EIR"]
  applies x := x.kind = .nf ∧ (x.about ∈ eirCommonClauses ∨ x.about = "29.524 4.5.2" ∧ x.nfType = "AMF")
  demands x := x.done = true
  respected := { nfType := "AMF", about := "29.524 4.5.2", done := true }
  broken := { nfType := "5G_EIR", about := "29.511 A", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirCommonClausesAreFollowed.watch : Watch eirCommonClausesAreFollowed where read := eirDecided .followsClause

/-- The nodes of the API support its content types, JSON and Problem Details. -/
abbrev eirContentTypesAreSupported : Rule (EirDecided .supportsContentType) where
  sources := [⟨"29.511", "6.1.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "5G-EIR"]
  applies x := x.kind = .nf ∧ x.about ∈ ["application/json", "application/problem+json"]
  demands x := x.done = true
  respected := { nfType := "AMF", about := "application/json", done := true }
  broken := { nfType := "5G_EIR", about := "application/problem+json", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirContentTypesAreSupported.watch : Watch eirContentTypesAreSupported where read := eirDecided .supportsContentType

/-! ## Features -/

/-- What a node supports, by the text: every node of the API, the feature ES3XX; the 5G-EIR, TLS; the 5G-EIR and the NRF, OAuth 2.0 with the grant of client credentials. -/
def eirSupportDue (x : EirDecided .supportsFeature) : Bool :=
  x.kind == .nf && (x.about == "ES3XX" || (x.about == "TLS" && x.byEir) || (x.about == "OAuth 2.0 with client credentials" && (x.byEir || x.nfType == "NRF")))

/-- The nodes support what the text asks of them (`eirSupportDue`): the consumers and the 5G-EIR, the mandatory feature ES3XX, the extended handling of redirections; the 5G-EIR, TLS; the 5G-EIR and the NRF, OAuth 2.0 with the grant of client credentials of RFC 6749 4.4. -/
abbrev eirRequiredSupport : Rule (EirDecided .supportsFeature) where
  sources := [⟨"29.511", "6.1.6"⟩, ⟨"29.511", "6.1.7.2"⟩, ⟨"29.511", "6.1.7.3"⟩]
  strength := .must
  actors := ["NF service consumer", "5G-EIR", "NRF"]
  applies x := eirSupportDue x = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "OAuth 2.0 with client credentials", done := true }
  broken := { nfType := "5G_EIR", about := "TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirRequiredSupport.watch : Watch eirRequiredSupport where read := eirDecided .supportsFeature

/-- A consumer that supports ES3XX handles 307 and 308 for every operation of the service. -/
abbrev eirRedirectionFeatureIsCarriedOut : Rule (EirDecided .actsOnFeature) where
  sources := [⟨"29.511", "6.1.6"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byEir = false ∧ x.about = "ES3XX" ∧ x.is .featureSupported = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "ES3XX", told := [(.featureSupported, true)], done := true }
  broken := { nfType := "AMF", about := "ES3XX", told := [(.featureSupported, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirRedirectionFeatureIsCarriedOut.watch : Watch eirRedirectionFeatureIsCarriedOut where read := eirDecided .actsOnFeature

/-- A consumer that does not support ES3XX handles redirections as in Release 15 only, not with the extended handling. -/
abbrev eirOldRedirectionWithoutTheFeature : Rule (EirDecided .actsOnFeature) where
  sources := [⟨"29.511", "6.1.6"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byEir = false ∧ x.about = "ES3XX" ∧ x.isNot .featureSupported = true
  demands x := x.done = false
  respected := { nfType := "AMF", about := "ES3XX", told := [(.featureSupported, false)], done := false }
  broken := { nfType := "AMF", about := "ES3XX", told := [(.featureSupported, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirOldRedirectionWithoutTheFeature.watch : Watch eirOldRedirectionWithoutTheFeature where read := eirDecided .actsOnFeature

/-! ## Security -/

/-- When its local configuration allows it, the access of a consumer to the API may be authorized with OAuth 2.0, with the grant of client credentials. -/
abbrev eirAccessMayUseOauth : Rule (EirDecided .usesOauth) where
  sources := [⟨"29.511", "6.1.7.1"⟩, ⟨"29.511", "6.1.7.3"⟩]
  strength := .may
  actors := ["NF service consumer", "5G-EIR"]
  applies x := x.kind = .nf ∧ x.is .configurationAllowsOauth = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.configurationAllowsOauth, true)], done := true }
  broken := { nfType := "AMF", told := [(.configurationAllowsOauth, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirAccessMayUseOauth.watch : Watch eirAccessMayUseOauth where read := eirDecided .usesOauth

/-- The NRF is the authorization server that gives the consumers the access tokens for the service of the 5G-EIR. -/
abbrev nrfGivesTokensForTheEir : Rule (EirDecided .issuesTokens) where
  sources := [⟨"29.511", "6.1.7.1"⟩, ⟨"29.511", "6.1.7.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.kind = .nf ∧ x.nfType = "NRF" ∧ x.is .tokenAsked = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.tokenAsked, true)], done := true }
  broken := { nfType := "NRF", told := [(.tokenAsked, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfGivesTokensForTheEir.watch : Watch nrfGivesTokensForTheEir where read := eirDecided .issuesTokens

/-- A 5G-EIR that receives an access token in the Authorization header checks the token, its expiry and its scope before it gives access to the resource, as RFC 6749 7 says. -/
abbrev eirValidatesTheToken : Rule (EirDecided .validatesToken) where
  sources := [⟨"29.511", "6.1.7.3"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := x.byEir = true ∧ x.is .tokenReceived = true
  demands x := x.done = true
  respected := { nfType := "5G_EIR", told := [(.tokenReceived, true)], done := true }
  broken := { nfType := "5G_EIR", told := [(.tokenReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirValidatesTheToken.watch : Watch eirValidatesTheToken where read := eirDecided .validatesToken

/-- Within a PLMN, the messages of the API are protected with TLS, unless other means give the security of the network. -/
abbrev eirUsesTlsInThePlmn : Rule (EirDecided .usesTls) where
  sources := [⟨"29.511", "6.1.7.2"⟩]
  strength := .must
  actors := ["NF service consumer", "5G-EIR"]
  applies x := x.kind = .nf ∧ x.is .insidePlmn = true ∧ x.isNot .protectedByOtherMeans = true
  demands x := x.done = true
  respected := { nfType := "5G_EIR", told := [(.insidePlmn, true), (.protectedByOtherMeans, false)], done := true }
  broken := { nfType := "AMF", told := [(.insidePlmn, true), (.protectedByOtherMeans, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirUsesTlsInThePlmn.watch : Watch eirUsesTlsInThePlmn where read := eirDecided .usesTls

end FiveG.Eir
