import FiveG.Security.Events

/-! Access tokens for the services of network functions (33.501 13.4.1.0 to 13.4.1.2): the roles, the request to the NRF, the grant, and the verification by the producer, in one network and between two.
"The NRF of the consumer" is the NRF of its PLMN: the vNRF when roaming, the cNRF in an interconnection. "The NRF of the producer" is the hNRF or the pNRF. Where an SNPN has its UEs authenticated by a credentials holder with AUSF and UDM, the consumer is in the SNPN and the producer at the holder, and the identity of the SNPN stands for that of a serving PLMN.
How the producer gets the public key of the NRF is free, and what the operator puts in the lifetime of a token is its choice. `TokenMessages.lean` has what the messages and the tokens themselves show. -/
namespace FiveG.Security

/-! ## Roles and registration (33.501 13.4.1.0, 13.4.1.1.1, 13.4.1.1A, 13.4.1.2.1) -/

def tokensAreSupportedCases : List SecurityCase :=
  [{ who := ["NRF", "NF"], deeds := ["supports the OAuth 2.0 authorization framework"] }]

/-- Every NRF and every other function supports the authorization by tokens. -/
abbrev tokensAreSupported : Rule (SecurityStep "says what it supports on the service based interfaces") where
  sources := [⟨"33.501", "13.4.1.0"⟩]
  strength := .must
  actors := ["NRF", "NF"]
  applies x := x.inCase tokensAreSupportedCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "supports the OAuth 2.0 authorization framework", done := true }
  broken := { roles := ["NRF"], deed := "supports the OAuth 2.0 authorization framework", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokensAreSupported.watch : Watch tokensAreSupported where read := onOccasion "says what it supports on the service based interfaces" tokensAreSupportedCases

def oauthHasItsRolesCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["acts as the OAuth 2.0 authorization server of its PLMN"] },
   { who := ["NRF"], so := ["consumer and producer are in different networks", "it is the NRF of the consumer"], deeds := ["authenticates the consumer"] },
   { who := ["NRF"], so := ["consumer and producer are in different networks", "it is the NRF of the producer"], deeds := ["generates the access token"] },
   { who := ["NF"], so := ["it is the consumer"], deeds := ["acts as the OAuth 2.0 client"] },
   { who := ["NF"], so := ["it is the producer"], deeds := ["acts as the OAuth 2.0 resource server"] }]

/-- The NRF is the authorization server of its network, the consumer the client and the producer the resource server. Between two networks it is the NRF of the consumer that authenticates the consumer, and the NRF of the producer that makes the token. -/
abbrev oauthHasItsRoles : Rule (SecurityStep "takes part in the authorization of a service access by OAuth 2.0") where
  sources := [⟨"33.501", "13.4.1.1.1"⟩, ⟨"33.501", "13.4.1.1A"⟩, ⟨"33.501", "13.4.1.2.1"⟩]
  strength := .must
  actors := ["NRF", "NF"]
  applies x := x.inCase oauthHasItsRolesCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "acts as the OAuth 2.0 authorization server of its PLMN", done := true }
  broken := { roles := ["NRF"], deed := "acts as the OAuth 2.0 authorization server of its PLMN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oauthHasItsRoles.watch : Watch oauthHasItsRoles where read := onOccasion "takes part in the authorization of a service access by OAuth 2.0" oauthHasItsRolesCases

def notificationsNeedNoTokenCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["applies the OAuth 2.0 framework to the notification"] }]

/-- The framework is not for notifications. -/
abbrev notificationsNeedNoToken : Rule (SecurityStep "sends a notification") where
  sources := [⟨"33.501", "13.4.1.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase notificationsNeedNoTokenCases
  demands x := x.done = false
  respected := { roles := ["NF"], deed := "applies the OAuth 2.0 framework to the notification", done := false }
  broken := { roles := ["NF"], deed := "applies the OAuth 2.0 framework to the notification", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationsNeedNoToken.watch : Watch notificationsNeedNoToken where read := onOccasion "sends a notification" notificationsNeedNoTokenCases

def clientMayRegisterByTheServiceCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["uses the NF service registration procedure"] },
   { who := ["NF"], deeds := ["uses OAM"] }]

/-- A consumer can register as client by the registration of NF services, or by operation and maintenance. -/
abbrev clientMayRegisterByTheService : Rule (SecurityStep "registers as OAuth 2.0 client with the NRF of its PLMN") where
  sources := [⟨"33.501", "13.4.1.1.1"⟩, ⟨"33.501", "13.4.1.2.1"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase clientMayRegisterByTheServiceCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "uses the NF service registration procedure", done := true }
  broken := { roles := ["NF"], deed := "uses the NF service registration procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientMayRegisterByTheService.watch : Watch clientMayRegisterByTheService where read := onOccasion "registers as OAuth 2.0 client with the NRF of its PLMN" clientMayRegisterByTheServiceCases

def clientIdIsTheInstanceCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["uses its NF Instance Id as the client id"] }]

/-- Its client id is its NF Instance Id. -/
abbrev clientIdIsTheInstance : Rule (SecurityStep "registers as OAuth 2.0 client with the NRF of its PLMN") where
  sources := [⟨"33.501", "13.4.1.1.1"⟩, ⟨"33.501", "13.4.1.2.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase clientIdIsTheInstanceCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "uses its NF Instance Id as the client id", done := true }
  broken := { roles := ["NF"], deed := "uses its NF Instance Id as the client id", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientIdIsTheInstance.watch : Watch clientIdIsTheInstance where read := onOccasion "registers as OAuth 2.0 client with the NRF of its PLMN" clientIdIsTheInstanceCases

def producerRegistersByTheServiceCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["uses the NF service registration procedure"] }]

/-- A producer registers by the registration of NF services. -/
abbrev producerRegistersByTheService : Rule (SecurityStep "registers as OAuth 2.0 resource server with the NRF of its PLMN") where
  sources := [⟨"33.501", "13.4.1.1.1"⟩, ⟨"33.501", "13.4.1.2.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerRegistersByTheServiceCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "uses the NF service registration procedure", done := true }
  broken := { roles := ["NF"], deed := "uses the NF service registration procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerRegistersByTheService.watch : Watch producerRegistersByTheService where read := onOccasion "registers as OAuth 2.0 resource server with the NRF of its PLMN" producerRegistersByTheServiceCases

def producerMayGiveAdditionalScopesCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["includes additional scope information in its NF profile", "gives the allowed resources and operations per NF type of the consumer", "gives the allowed resources and operations per NF instance ID of the consumer"] }]

/-- Its profile can have additional scopes: which operations are allowed on which resources, for a type of consumer or for one instance. -/
abbrev producerMayGiveAdditionalScopes : Rule (SecurityStep "registers as OAuth 2.0 resource server with the NRF of its PLMN") where
  sources := [⟨"33.501", "13.4.1.1.1"⟩, ⟨"33.501", "13.4.1.2.1"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase producerMayGiveAdditionalScopesCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "includes additional scope information in its NF profile", done := true }
  broken := { roles := ["NF"], deed := "includes additional scope information in its NF profile", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerMayGiveAdditionalScopes.watch : Watch producerMayGiveAdditionalScopes where read := onOccasion "registers as OAuth 2.0 resource server with the NRF of its PLMN" producerMayGiveAdditionalScopesCases

def registrationIsAnsweredCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["stores the NF profile", "responds successfully after it has stored the profile"] }]

/-- The NRF stores the profile and then answers with success. -/
abbrev registrationIsAnswered : Rule (SecurityStep "receives the registration of a producer as resource server") where
  sources := [⟨"33.501", "13.4.1.1.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase registrationIsAnsweredCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "stores the NF profile", done := true }
  broken := { roles := ["NRF"], deed := "stores the NF profile", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationIsAnswered.watch : Watch registrationIsAnswered where read := onOccasion "receives the registration of a producer as resource server" registrationIsAnsweredCases

/-! ## The request for a token (33.501 13.4.1.1.2, 13.4.1.1.3, 13.4.1.2.2) -/

def tokenIsRequestedFromTheOwnNrfCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["requests the token with Nnrf_AccessToken_Get", "sends the request to the NRF of its PLMN where it is registered as OAuth 2.0 client"] }]

/-- The consumer asks by Nnrf_AccessToken_Get the NRF of its own network in which it is registered as client, for a service of its network as of another. -/
abbrev tokenIsRequestedFromTheOwnNrf : Rule (SecurityStep "needs an access token from the NRF for a service") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.1.3"⟩, ⟨"33.501", "13.4.1.1A"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase tokenIsRequestedFromTheOwnNrfCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "requests the token with Nnrf_AccessToken_Get", done := true }
  broken := { roles := ["NF"], deed := "requests the token with Nnrf_AccessToken_Get", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenIsRequestedFromTheOwnNrf.watch : Watch tokenIsRequestedFromTheOwnNrf where read := onOccasion "needs an access token from the NRF for a service" tokenIsRequestedFromTheOwnNrfCases

def requestMayNarrowTheProducersCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the token is for producers of an NF type"], deeds := ["includes a list of S-NSSAIs or of NSI IDs of the expected producers", "includes the NF Set ID of the expected producers", "includes the NF Service Set ID of the expected producers"] }]

/-- For producers of a type, the request can name their S-NSSAIs or NSI IDs, and their NF set or NF service set. -/
abbrev requestMayNarrowTheProducers : Rule (SecurityStep "needs an access token from the NRF for a service") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase requestMayNarrowTheProducersCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the token is for producers of an NF type", true)], deed := "includes a list of S-NSSAIs or of NSI IDs of the expected producers", done := true }
  broken := { roles := ["NF"], facts := [("the token is for producers of an NF type", true)], deed := "includes a list of S-NSSAIs or of NSI IDs of the expected producers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayNarrowTheProducers.watch : Watch requestMayNarrowTheProducers where read := onOccasion "needs an access token from the NRF for a service" requestMayNarrowTheProducersCases

def requestMayTellMoreOfTheConsumerCases : List SecurityCase :=
  [{ who := ["NF"], no := ["the producer is in another PLMN"], deeds := ["includes the PLMN ID(s) of the consumer"] },
   { who := ["NF"], so := ["the token is for producers of an NF type"], no := ["the producer is in another PLMN"], deeds := ["includes a list of S-NSSAIs of the consumer"] }]

/-- In one network, the request can have the PLMN IDs of the consumer and, for producers of a type, its S-NSSAIs. -/
abbrev requestMayTellMoreOfTheConsumer : Rule (SecurityStep "needs an access token from the NRF for a service") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase requestMayTellMoreOfTheConsumerCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the producer is in another PLMN", false)], deed := "includes the PLMN ID(s) of the consumer", done := true }
  broken := { roles := ["NF"], facts := [("the producer is in another PLMN", false)], deed := "includes the PLMN ID(s) of the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayTellMoreOfTheConsumer.watch : Watch requestMayTellMoreOfTheConsumer where read := onOccasion "needs an access token from the NRF for a service" requestMayTellMoreOfTheConsumerCases

def requestMayHaveAdditionalScopesCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the token is for producers of an NF type"], deeds := ["includes additional scope information"] },
   { who := ["NF"], no := ["the token is for producers of an NF type", "the producer is in another PLMN"], deeds := ["includes additional scope information"] }]

/-- It can have additional scopes: the resources and the operations on them. -/
abbrev requestMayHaveAdditionalScopes : Rule (SecurityStep "needs an access token from the NRF for a service") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase requestMayHaveAdditionalScopesCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the token is for producers of an NF type", true)], deed := "includes additional scope information", done := true }
  broken := { roles := ["NF"], facts := [("the token is for producers of an NF type", true)], deed := "includes additional scope information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayHaveAdditionalScopes.watch : Watch requestMayHaveAdditionalScopes where read := onOccasion "needs an access token from the NRF for a service" requestMayHaveAdditionalScopesCases

def tokenMayBeStoredCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["stores the token"] },
   { who := ["NF"], so := ["the token is still valid", "the scope and the audience of the token cover this access"], deeds := ["uses the token again for another service access"] }]

/-- The consumer can store the token, and use it again during its validity for the services and the producers that its scope and its audience name. -/
abbrev tokenMayBeStored : Rule (SecurityStep "has received an access token from the NRF") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase tokenMayBeStoredCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "stores the token", done := true }
  broken := { roles := ["NF"], deed := "stores the token", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenMayBeStored.watch : Watch tokenMayBeStored where read := onOccasion "has received an access token from the NRF" tokenMayBeStoredCases

def tokenIsNotReusedElsewhereCases : List SecurityCase :=
  [{ who := ["NF"], no := ["the token is still valid"], deeds := ["uses the token again for another service access"] },
   { who := ["NF"], no := ["the scope and the audience of the token cover this access"], deeds := ["uses the token again for another service access"] }]

/-- After that time, or for another service or producer, it is not used again. -/
abbrev tokenIsNotReusedElsewhere : Rule (SecurityStep "has received an access token from the NRF") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase tokenIsNotReusedElsewhereCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("the token is still valid", false)], deed := "uses the token again for another service access", done := false }
  broken := { roles := ["NF"], facts := [("the token is still valid", false)], deed := "uses the token again for another service access", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenIsNotReusedElsewhere.watch : Watch tokenIsNotReusedElsewhere where read := onOccasion "has received an access token from the NRF" tokenIsNotReusedElsewhereCases

/-! ## The grant by the NRF (33.501 13.4.1.1.2, 13.4.1.2.2) -/

def nrfVerifiesTheRequestCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the request comes from a consumer of its PLMN"], deeds := ["verifies the NF instance ID against the certificate or the profile of the consumer"] },
   { who := ["NRF"], so := ["the request comes from a consumer of its PLMN", "the request has the NF type of the consumer"], deeds := ["verifies the NF type against the certificate or the profile of the consumer"] },
   { who := ["NRF"], so := ["the request comes from a consumer of its PLMN", "the request has PLMN IDs of the consumer"], deeds := ["verifies the PLMN IDs against the certificate or the profile of the consumer"] }]

/-- The NRF of the consumer verifies that the NF instance ID, the NF type and the PLMN IDs of the request, as far as they are there, are those of the certificate of the consumer or of its profile. -/
abbrev nrfVerifiesTheRequest : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.1.3"⟩, ⟨"33.501", "13.4.1.1A"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfVerifiesTheRequestCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true)], deed := "verifies the NF instance ID against the certificate or the profile of the consumer", done := true }
  broken := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true)], deed := "verifies the NF instance ID against the certificate or the profile of the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfVerifiesTheRequest.watch : Watch nrfVerifiesTheRequest where read := onOccasion "receives an access token request" nrfVerifiesTheRequestCases

def falseRequestStopsCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the request comes from a consumer of its PLMN"], no := ["the parameters of the request are verified with success"], deeds := ["processes the request further"] }]

/-- A request that fails this is not processed further. -/
abbrev falseRequestStops : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.1.3"⟩, ⟨"33.501", "13.4.1.1A"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase falseRequestStopsCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the parameters of the request are verified with success", false)], deed := "processes the request further", done := false }
  broken := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the parameters of the request are verified with success", false)], deed := "processes the request further", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def falseRequestStops.watch : Watch falseRequestStops where read := onOccasion "receives an access token request" falseRequestStopsCases

def nrfChecksTheAuthorizationCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["this NRF decides on the authorization of the consumer", "the parameters of the request are verified with success"], deeds := ["checks whether the consumer is authorized to access the requested services"] }]

/-- The NRF where the decision lies checks whether the consumer may have the services: in one network its own NRF, between two the NRF of the producer. -/
abbrev nrfChecksTheAuthorization : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.1.3"⟩, ⟨"33.501", "13.4.1.1A"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfChecksTheAuthorizationCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true)], deed := "checks whether the consumer is authorized to access the requested services", done := true }
  broken := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true)], deed := "checks whether the consumer is authorized to access the requested services", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfChecksTheAuthorization.watch : Watch nrfChecksTheAuthorization where read := onOccasion "receives an access token request" nrfChecksTheAuthorizationCases

def nrfLooksAtTheSlicesCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["this NRF decides on the authorization of the consumer", "the request comes from a consumer of its PLMN", "the parameters of the request are verified with success"], deeds := ["verifies the S-NSSAIs of the consumer", "checks for restrictions of the consumer by the slices of the producers"] }]

/-- In one network, it also verifies the S-NSSAIs of the consumer, and whether the slices for which the producers offer their services restrict this consumer. -/
abbrev nrfLooksAtTheSlices : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfLooksAtTheSlicesCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the request comes from a consumer of its PLMN", true), ("the parameters of the request are verified with success", true)], deed := "verifies the S-NSSAIs of the consumer", done := true }
  broken := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the request comes from a consumer of its PLMN", true), ("the parameters of the request are verified with success", true)], deed := "verifies the S-NSSAIs of the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfLooksAtTheSlices.watch : Watch nrfLooksAtTheSlices where read := onOccasion "receives an access token request" nrfLooksAtTheSlicesCases

def authorizedConsumerGetsATokenCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["this NRF decides on the authorization of the consumer", "the parameters of the request are verified with success", "the consumer is authorized to access the requested service"], deeds := ["generates an access token with the appropriate claims", "protects the token by RFC 7515 with a digital signature or a MAC", "sends the token in the Nnrf_AccessToken_Get response"] }]

/-- An authorized consumer gets a token with its claims, protected by JWS with a signature or a MAC, in the response of Nnrf_AccessToken_Get. Towards another network the response goes to the NRF of the consumer. -/
abbrev authorizedConsumerGetsAToken : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.1.3"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase authorizedConsumerGetsATokenCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true), ("the consumer is authorized to access the requested service", true)], deed := "generates an access token with the appropriate claims", done := true }
  broken := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true), ("the consumer is authorized to access the requested service", true)], deed := "generates an access token with the appropriate claims", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizedConsumerGetsAToken.watch : Watch authorizedConsumerGetsAToken where read := onOccasion "receives an access token request" authorizedConsumerGetsATokenCases

def unauthorizedConsumerGetsNoTokenCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["this NRF decides on the authorization of the consumer"], no := ["the consumer is authorized to access the requested service"], deeds := ["issues an access token to the consumer"] }]

/-- One that is not authorized gets no token. -/
abbrev unauthorizedConsumerGetsNoToken : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase unauthorizedConsumerGetsNoTokenCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the consumer is authorized to access the requested service", false)], deed := "issues an access token to the consumer", done := false }
  broken := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the consumer is authorized to access the requested service", false)], deed := "issues an access token to the consumer", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedConsumerGetsNoToken.watch : Watch unauthorizedConsumerGetsNoToken where read := onOccasion "receives an access token request" unauthorizedConsumerGetsNoTokenCases

def refusalIsAnOauthErrorCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["this NRF decides on the authorization of the consumer", "the token is for producers of an NF type"], no := ["the consumer is authorized to access the requested service"], deeds := ["replies with an OAuth 2.0 error response of RFC 6749"] }]

/-- The answer is then an error response of OAuth 2.0. The text says so of a request for a type of producers, and nothing of one for a given producer. -/
abbrev refusalIsAnOauthError : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase refusalIsAnOauthErrorCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the token is for producers of an NF type", true), ("the consumer is authorized to access the requested service", false)], deed := "replies with an OAuth 2.0 error response of RFC 6749", done := true }
  broken := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the token is for producers of an NF type", true), ("the consumer is authorized to access the requested service", false)], deed := "replies with an OAuth 2.0 error response of RFC 6749", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalIsAnOauthError.watch : Watch refusalIsAnOauthError where read := onOccasion "receives an access token request" refusalIsAnOauthErrorCases

def tokenFollowsItsProfileCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["this NRF decides on the authorization of the consumer", "the parameters of the request are verified with success", "the consumer is authorized to access the requested service"], deeds := ["makes the access token by the JWS profile of 33.210 6.3.3"] }]

/-- The token keeps to the JWS profile of 33.210 6.3.3. -/
abbrev tokenFollowsItsProfile : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.0"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase tokenFollowsItsProfileCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true), ("the consumer is authorized to access the requested service", true)], deed := "makes the access token by the JWS profile of 33.210 6.3.3", done := true }
  broken := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true), ("the consumer is authorized to access the requested service", true)], deed := "makes the access token by the JWS profile of 33.210 6.3.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenFollowsItsProfile.watch : Watch tokenFollowsItsProfile where read := onOccasion "receives an access token request" tokenFollowsItsProfileCases

def unregisteredClientCanGetATokenCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["this NRF decides on the authorization of the consumer", "the parameters of the request are verified with success", "the consumer is authorized to access the requested service", "the NRF can authenticate the consumer"], no := ["the consumer is registered as OAuth 2.0 client"], deeds := ["sends the token in the Nnrf_AccessToken_Get response"] }]

/-- A function that did not register as client can get a token too, when the NRF can authenticate and authorize it at the request. -/
abbrev unregisteredClientCanGetAToken : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase unregisteredClientCanGetATokenCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true), ("the consumer is authorized to access the requested service", true), ("the NRF can authenticate the consumer", true), ("the consumer is registered as OAuth 2.0 client", false)], deed := "sends the token in the Nnrf_AccessToken_Get response", done := true }
  broken := { roles := ["NRF"], facts := [("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true), ("the consumer is authorized to access the requested service", true), ("the NRF can authenticate the consumer", true), ("the consumer is registered as OAuth 2.0 client", false)], deed := "sends the token in the Nnrf_AccessToken_Get response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unregisteredClientCanGetAToken.watch : Watch unregisteredClientCanGetAToken where read := onOccasion "receives an access token request" unregisteredClientCanGetATokenCases

def claimsMayRestrictTheTokenCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["includes a list of S-NSSAIs or of NSI IDs of the producers", "includes the time of issue (iat)"] },
   { who := ["NRF"], so := ["the token is for producers of an NF type"], deeds := ["includes the NF Set ID or the NF Service Set ID of the producers"] },
   { who := ["NRF"], so := ["the token is for producers of an NF type"], deeds := ["includes additional scope information"] },
   { who := ["NRF"], no := ["the token is for producers of an NF type", "the producer is in another PLMN"], deeds := ["includes additional scope information"] }]

/-- The claims can have the S-NSSAIs or the NSI IDs of the producers, the time of issue and, for a type of producers, their NF set or NF service set. They can have additional scopes, but the text does not list these for one given producer of another network. -/
abbrev claimsMayRestrictTheToken : Rule (SecurityStep "makes the claims of an access token") where
  sources := [⟨"33.501", "13.4.1.0"⟩, ⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.inCase claimsMayRestrictTheTokenCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "includes a list of S-NSSAIs or of NSI IDs of the producers", done := true }
  broken := { roles := ["NRF"], deed := "includes a list of S-NSSAIs or of NSI IDs of the producers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def claimsMayRestrictTheToken.watch : Watch claimsMayRestrictTheToken where read := onOccasion "makes the claims of an access token" claimsMayRestrictTheTokenCases

/-! ## Several NRFs and two networks (33.501 13.4.1.1.3, 13.4.1.1A, 13.4.1.2.2) -/

def consumerIsAuthenticatedByItsNrfCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the request comes from a consumer of its PLMN", "the request comes directly from the consumer"], deeds := ["authenticates the consumer"] }]

/-- The NRF that gets the request of a consumer of its network authenticates it. -/
abbrev consumerIsAuthenticatedByItsNrf : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.3"⟩, ⟨"33.501", "13.4.1.1A"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase consumerIsAuthenticatedByItsNrfCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the request comes directly from the consumer", true)], deed := "authenticates the consumer", done := true }
  broken := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the request comes directly from the consumer", true)], deed := "authenticates the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerIsAuthenticatedByItsNrf.watch : Watch consumerIsAuthenticatedByItsNrf where read := onOccasion "receives an access token request" consumerIsAuthenticatedByItsNrfCases

def requestMayGoToAnotherNrfCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the request comes from a consumer of its PLMN", "the consumer is authenticated with success", "the parameters of the request are verified with success"], deeds := ["forwards the request to another NRF"] }]

/-- After this authentication and the verification of the parameters, it can forward the request to another NRF. -/
abbrev requestMayGoToAnotherNrf : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.inCase requestMayGoToAnotherNrfCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the consumer is authenticated with success", true), ("the parameters of the request are verified with success", true)], deed := "forwards the request to another NRF", done := true }
  broken := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the consumer is authenticated with success", true), ("the parameters of the request are verified with success", true)], deed := "forwards the request to another NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayGoToAnotherNrf.watch : Watch requestMayGoToAnotherNrf where read := onOccasion "receives an access token request" requestMayGoToAnotherNrfCases

def requestIsNotForwardedUnverifiedCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the request comes from a consumer of its PLMN"], no := ["the consumer is authenticated with success"], deeds := ["forwards the request to another NRF", "forwards the request to the NRF of the PLMN of the producer"] },
   { who := ["NRF"], so := ["the request comes from a consumer of its PLMN"], no := ["the parameters of the request are verified with success"], deeds := ["forwards the request to another NRF", "forwards the request to the NRF of the PLMN of the producer"] }]

/-- Before that, it forwards nothing. -/
abbrev requestIsNotForwardedUnverified : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.3"⟩, ⟨"33.501", "13.4.1.1A"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase requestIsNotForwardedUnverifiedCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the consumer is authenticated with success", false)], deed := "forwards the request to another NRF", done := false }
  broken := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the consumer is authenticated with success", false)], deed := "forwards the request to another NRF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestIsNotForwardedUnverified.watch : Watch requestIsNotForwardedUnverified where read := onOccasion "receives an access token request" requestIsNotForwardedUnverifiedCases

def requestReachesTheNrfOfTheProducerCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the request comes from a consumer of its PLMN", "the producer is registered at another NRF of its PLMN", "the consumer is authenticated with success", "the parameters of the request are verified with success"], deeds := ["determines the NRF where the producer is registered", "forwards the request to another NRF"] }]

/-- For a producer that is registered elsewhere in the network, the NRF finds the NRF where it is registered, by 29.510 5.4.2.2.2, and forwards the request to it. -/
abbrev requestReachesTheNrfOfTheProducer : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase requestReachesTheNrfOfTheProducerCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the producer is registered at another NRF of its PLMN", true), ("the consumer is authenticated with success", true), ("the parameters of the request are verified with success", true)], deed := "determines the NRF where the producer is registered", done := true }
  broken := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the producer is registered at another NRF of its PLMN", true), ("the consumer is authenticated with success", true), ("the parameters of the request are verified with success", true)], deed := "determines the NRF where the producer is registered", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestReachesTheNrfOfTheProducer.watch : Watch requestReachesTheNrfOfTheProducer where read := onOccasion "receives an access token request" requestReachesTheNrfOfTheProducerCases

def localNrfIssuesTheTokenCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the producer registered its profile at this NRF", "this NRF decides on the authorization of the consumer", "the parameters of the request are verified with success"], deeds := ["checks whether the consumer is authorized to access the requested services"] },
   { who := ["NRF"], so := ["the producer registered its profile at this NRF", "this NRF decides on the authorization of the consumer", "the parameters of the request are verified with success", "the consumer is authorized to access the requested service"], deeds := ["issues the token and signs it with its private key"] }]

/-- The NRF where the producer registered its profile checks the authorization, and issues and signs the token itself. -/
abbrev localNrfIssuesTheToken : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase localNrfIssuesTheTokenCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the producer registered its profile at this NRF", true), ("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true)], deed := "checks whether the consumer is authorized to access the requested services", done := true }
  broken := { roles := ["NRF"], facts := [("the producer registered its profile at this NRF", true), ("this NRF decides on the authorization of the consumer", true), ("the parameters of the request are verified with success", true)], deed := "checks whether the consumer is authorized to access the requested services", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localNrfIssuesTheToken.watch : Watch localNrfIssuesTheToken where read := onOccasion "receives an access token request" localNrfIssuesTheTokenCases

def forwardingNrfIsTrustedCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["another NRF forwarded the request"], no := ["it trusts the NRF that forwarded the request"], deeds := ["issues an access token to the consumer"] }]

/-- A request that another NRF forwarded needs the trust of the NRF of the producer in that NRF: without it, no token is issued. -/
abbrev forwardingNrfIsTrusted : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase forwardingNrfIsTrustedCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("another NRF forwarded the request", true), ("it trusts the NRF that forwarded the request", false)], deed := "issues an access token to the consumer", done := false }
  broken := { roles := ["NRF"], facts := [("another NRF forwarded the request", true), ("it trusts the NRF that forwarded the request", false)], deed := "issues an access token to the consumer", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingNrfIsTrusted.watch : Watch forwardingNrfIsTrusted where read := onOccasion "receives an access token request" forwardingNrfIsTrustedCases

def requestGoesToTheOtherNetworkCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the request comes from a consumer of its PLMN", "the producer is in another PLMN", "the consumer is authenticated with success", "the parameters of the request are verified with success"], deeds := ["identifies the NRF of the other PLMN by the home PLMN ID", "forwards the request to the NRF of the PLMN of the producer", "forwards the parameters that it obtained from the consumer, with the NF type of the consumer"] }]

/-- For a producer of another PLMN, the NRF of the consumer finds the NRF there by the home PLMN ID, asks it for a token, and forwards to it the parameters that it got, with the NF type of the consumer. -/
abbrev requestGoesToTheOtherNetwork : Rule (SecurityStep "receives an access token request") where
  sources := [⟨"33.501", "13.4.1.1A"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase requestGoesToTheOtherNetworkCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the producer is in another PLMN", true), ("the consumer is authenticated with success", true), ("the parameters of the request are verified with success", true)], deed := "identifies the NRF of the other PLMN by the home PLMN ID", done := true }
  broken := { roles := ["NRF"], facts := [("the request comes from a consumer of its PLMN", true), ("the producer is in another PLMN", true), ("the consumer is authenticated with success", true), ("the parameters of the request are verified with success", true)], deed := "identifies the NRF of the other PLMN by the home PLMN ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestGoesToTheOtherNetwork.watch : Watch requestGoesToTheOtherNetwork where read := onOccasion "receives an access token request" requestGoesToTheOtherNetworkCases

def answerGoesBackToTheConsumerCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["forwards the Nnrf_AccessToken_Get response or the error message to the consumer"] }]

/-- The NRF of the consumer forwards the response or the error to the consumer. -/
abbrev answerGoesBackToTheConsumer : Rule (SecurityStep "receives from the NRF of another PLMN the answer to a token request") where
  sources := [⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase answerGoesBackToTheConsumerCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "forwards the Nnrf_AccessToken_Get response or the error message to the consumer", done := true }
  broken := { roles := ["NRF"], deed := "forwards the Nnrf_AccessToken_Get response or the error message to the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerGoesBackToTheConsumer.watch : Watch answerGoesBackToTheConsumer where read := onOccasion "receives from the NRF of another PLMN the answer to a token request" answerGoesBackToTheConsumerCases

/-! ## Service access with a token (33.501 13.4.1.1.2, 13.4.1.2.2) -/

def serviceRequestHasTheTokenCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["includes the access token in the service request"] }]

/-- The request of the consumer has the token. -/
abbrev serviceRequestHasTheToken : Rule (SecurityStep "requests a service from a producer with token-based authorization") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase serviceRequestHasTheTokenCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "includes the access token in the service request", done := true }
  broken := { roles := ["NF"], deed := "includes the access token in the service request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceRequestHasTheToken.watch : Watch serviceRequestHasTheToken where read := onOccasion "requests a service from a producer with token-based authorization" serviceRequestHasTheTokenCases

def bothEndsAuthenticateCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["authenticates the producer by clause 13.3"] }]

/-- Consumer and producer authenticate each other by 13.3. -/
abbrev bothEndsAuthenticate : Rule (SecurityStep "requests a service from a producer with token-based authorization") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase bothEndsAuthenticateCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "authenticates the producer by clause 13.3", done := true }
  broken := { roles := ["NF"], deed := "authenticates the producer by clause 13.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothEndsAuthenticate.watch : Watch bothEndsAuthenticate where read := onOccasion "requests a service from a producer with token-based authorization" bothEndsAuthenticateCases

def producerAuthenticatesTheConsumerCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["authenticates the consumer by clause 13.3"] }]

/-- So does the producer with the consumer. -/
abbrev producerAuthenticatesTheConsumer : Rule (SecurityStep "receives a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerAuthenticatesTheConsumerCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "authenticates the consumer by clause 13.3", done := true }
  broken := { roles := ["NF"], deed := "authenticates the consumer by clause 13.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerAuthenticatesTheConsumer.watch : Watch producerAuthenticatesTheConsumer where read := onOccasion "receives a service request with an access token" producerAuthenticatesTheConsumerCases

def scopesMayBeDiscoveredCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["discovers a producer with the requested additional scopes before the request"] }]

/-- Before, a discovery with the additional scopes can find a producer that is able to authorize the request. -/
abbrev scopesMayBeDiscovered : Rule (SecurityStep "requests a service from a producer with token-based authorization") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase scopesMayBeDiscoveredCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "discovers a producer with the requested additional scopes before the request", done := true }
  broken := { roles := ["NF"], deed := "discovers a producer with the requested additional scopes before the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopesMayBeDiscovered.watch : Watch scopesMayBeDiscovered where read := onOccasion "requests a service from a producer with token-based authorization" scopesMayBeDiscoveredCases

def issuerAndIntegrityAreVerifiedCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["checks that the issuer claim is an authorization server allowed to issue tokens for it", "verifies the signature with the public key of the NRF, or the MAC with the shared secret"] }]

/-- The producer checks that the issuer is the NRF, or the NRF set, that may issue tokens for it, and verifies the signature with the public key of the NRF or the MAC with the shared secret. -/
abbrev issuerAndIntegrityAreVerified : Rule (SecurityStep "receives a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase issuerAndIntegrityAreVerifiedCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "checks that the issuer claim is an authorization server allowed to issue tokens for it", done := true }
  broken := { roles := ["NF"], deed := "checks that the issuer claim is an authorization server allowed to issue tokens for it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def issuerAndIntegrityAreVerified.watch : Watch issuerAndIntegrityAreVerified where read := onOccasion "receives a service request with an access token" issuerAndIntegrityAreVerifiedCases

def claimsAreVerifiedCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the integrity check of the token is successful", "consumer and producer communicate directly"], deeds := ["checks that the subject claim is the NF Instance ID in the TLS client certificate of the consumer"] },
   { who := ["NF"], so := ["the integrity check of the token is successful"], deeds := ["checks that the audience claim is its own identity or its NF type", "checks by the current time that the token has not expired"] },
   { who := ["NF"], so := ["the integrity check of the token is successful", "the token has a list of S-NSSAIs or of NSI IDs"], deeds := ["checks that one of the S-NSSAIs or NSI IDs that it serves is in the list of the token"] },
   { who := ["NF"], so := ["the integrity check of the token is successful", "the token has an NF Set ID"], deeds := ["checks that the NF Set ID of the token is its own"] },
   { who := ["NF"], so := ["the integrity check of the token is successful", "the token has an NF Service Set ID"], deeds := ["checks by the NF Service Set ID of the token that the consumer is authorized for the service"] },
   { who := ["NF"], so := ["the integrity check of the token is successful", "the token has a scope"], deeds := ["checks that the scope matches the requested service operation"] },
   { who := ["NF"], so := ["the integrity check of the token is successful", "the token has additional scope information"], deeds := ["checks that the additional scope matches the requested service operation"] }]

/-- Once the token is found whole, the producer verifies its claims: the subject against the certificate of the consumer where they speak directly, the audience, one of its slices at least, its NF set, its NF service set, the scope, the additional scopes and the expiration time. -/
abbrev claimsAreVerified : Rule (SecurityStep "receives a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase claimsAreVerifiedCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the integrity check of the token is successful", true), ("consumer and producer communicate directly", true)], deed := "checks that the subject claim is the NF Instance ID in the TLS client certificate of the consumer", done := true }
  broken := { roles := ["NF"], facts := [("the integrity check of the token is successful", true), ("consumer and producer communicate directly", true)], deed := "checks that the subject claim is the NF Instance ID in the TLS client certificate of the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def claimsAreVerified.watch : Watch claimsAreVerified where read := onOccasion "receives a service request with an access token" claimsAreVerifiedCases

def moreMayBeVerifiedCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the integrity check of the token is successful", "the request is for information related to a specific UE"], deeds := ["checks that the slices of the token include one to which the UE is registered"] },
   { who := ["NF"], so := ["the integrity check of the token is successful", "the token has a time of issue"], deeds := ["rejects the token for its time of issue (iat) by its local policy"] },
   { who := ["NF"], so := ["the integrity check of the token is successful", "the request has a client credentials assertion"], deeds := ["verifies the client credentials assertion by 13.3.8.3", "checks that the subject of the token is the subject of the assertion"] }]

/-- It can also check that the consumer may access a slice to which the UE of the request is registered; refuse the token for its time of issue by its local policy; and verify a client credentials assertion that came along, and that both name the same consumer. -/
abbrev moreMayBeVerified : Rule (SecurityStep "receives a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase moreMayBeVerifiedCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the integrity check of the token is successful", true), ("the request is for information related to a specific UE", true)], deed := "checks that the slices of the token include one to which the UE is registered", done := true }
  broken := { roles := ["NF"], facts := [("the integrity check of the token is successful", true), ("the request is for information related to a specific UE", true)], deed := "checks that the slices of the token include one to which the UE is registered", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moreMayBeVerified.watch : Watch moreMayBeVerified where read := onOccasion "receives a service request with an access token" moreMayBeVerifiedCases

def validTokenOpensTheServiceCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the verification of the token is successful"], deeds := ["executes the requested service", "responds to the consumer"] }]

/-- After a successful verification, the producer executes the service and answers. -/
abbrev validTokenOpensTheService : Rule (SecurityStep "receives a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase validTokenOpensTheServiceCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the verification of the token is successful", true)], deed := "executes the requested service", done := true }
  broken := { roles := ["NF"], facts := [("the verification of the token is successful", true)], deed := "executes the requested service", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validTokenOpensTheService.watch : Watch validTokenOpensTheService where read := onOccasion "receives a service request with an access token" validTokenOpensTheServiceCases

def invalidTokenIsRefusedCases : List SecurityCase :=
  [{ who := ["NF"], no := ["the verification of the token is successful"], deeds := ["replies with an OAuth 2.0 error response of RFC 6749"] }]

/-- Otherwise it answers with an error response of OAuth 2.0. -/
abbrev invalidTokenIsRefused : Rule (SecurityStep "receives a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase invalidTokenIsRefusedCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the verification of the token is successful", false)], deed := "replies with an OAuth 2.0 error response of RFC 6749", done := true }
  broken := { roles := ["NF"], facts := [("the verification of the token is successful", false)], deed := "replies with an OAuth 2.0 error response of RFC 6749", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidTokenIsRefused.watch : Watch invalidTokenIsRefused where read := onOccasion "receives a service request with an access token" invalidTokenIsRefusedCases

def invalidTokenOpensNothingCases : List SecurityCase :=
  [{ who := ["NF"], no := ["the verification of the token is successful"], deeds := ["executes the requested service"] }]

/-- Then it does not execute the service. -/
abbrev invalidTokenOpensNothing : Rule (SecurityStep "receives a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase invalidTokenOpensNothingCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("the verification of the token is successful", false)], deed := "executes the requested service", done := false }
  broken := { roles := ["NF"], facts := [("the verification of the token is successful", false)], deed := "executes the requested service", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidTokenOpensNothing.watch : Watch invalidTokenOpensNothing where read := onOccasion "receives a service request with an access token" invalidTokenOpensNothingCases

def networkOfTheProducerIsVerifiedCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the integrity check of the token is successful", "the token has the claim producerPlmnId or producerSnpnId"], deeds := ["verifies that the network ID in the API request is the one in the claims of the token"] },
   { who := ["NF"], so := ["the integrity check of the token is successful", "the token has the claim producerPlmnId"], no := ["the consumer is in an SNPN that uses a credentials holder"], deeds := ["checks that the home PLMN ID of the token is its own PLMN"] },
   { who := ["NF"], so := ["the integrity check of the token is successful", "the token has the claim producerPlmnId or producerSnpnId", "the consumer is in an SNPN that uses a credentials holder"], deeds := ["verifies the SNPN ID of the serving SNPN and the SNPN ID or PLMN ID of the credentials holder"] }]

/-- With the network of the producer in the token, the producer verifies that it is the one that the API request names, and that it is its own. At a credentials holder, it verifies the SNPN ID of the serving SNPN and the SNPN or PLMN ID of the holder in the place of the two PLMN IDs. -/
abbrev networkOfTheProducerIsVerified : Rule (SecurityStep "receives a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase networkOfTheProducerIsVerifiedCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the integrity check of the token is successful", true), ("the token has the claim producerPlmnId or producerSnpnId", true)], deed := "verifies that the network ID in the API request is the one in the claims of the token", done := true }
  broken := { roles := ["NF"], facts := [("the integrity check of the token is successful", true), ("the token has the claim producerPlmnId or producerSnpnId", true)], deed := "verifies that the network ID in the API request is the one in the claims of the token", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkOfTheProducerIsVerified.watch : Watch networkOfTheProducerIsVerified where read := onOccasion "receives a service request with an access token" networkOfTheProducerIsVerifiedCases

def networkOfTheConsumerIsVerifiedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the token has the claim consumerPlmnId"], deeds := ["checks that the serving PLMN ID of the token is the remote PLMN ID"] },
   { who := ["SEPP"], so := ["the peer network is an SNPN", "the token has the claim consumerSnpnId"], deeds := ["checks that the SNPN ID of the consumer in the token is that of the peer network"] }]

/-- The SEPP of the producer checks that the serving PLMN in the claims of the token is the remote PLMN, or the SNPN of the consumer that of the peer network. -/
abbrev networkOfTheConsumerIsVerified : Rule (SecurityStep "receives over N32-f a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase networkOfTheConsumerIsVerifiedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the token has the claim consumerPlmnId", true)], deed := "checks that the serving PLMN ID of the token is the remote PLMN ID", done := true }
  broken := { roles := ["SEPP"], facts := [("the token has the claim consumerPlmnId", true)], deed := "checks that the serving PLMN ID of the token is the remote PLMN ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkOfTheConsumerIsVerified.watch : Watch networkOfTheConsumerIsVerified where read := onOccasion "receives over N32-f a service request with an access token" networkOfTheConsumerIsVerifiedCases

def contextMayServeForTheCheckCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the token has the claim consumerPlmnId", "PRINS is used on N32-f"], deeds := ["checks the serving PLMN ID of the token against the PLMN IDs of the N32-f context"] }]

/-- With PRINS, the PLMN IDs of the N32-f context can serve for this. -/
abbrev contextMayServeForTheCheck : Rule (SecurityStep "receives over N32-f a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.2.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase contextMayServeForTheCheckCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the token has the claim consumerPlmnId", true), ("PRINS is used on N32-f", true)], deed := "checks the serving PLMN ID of the token against the PLMN IDs of the N32-f context", done := true }
  broken := { roles := ["SEPP"], facts := [("the token has the claim consumerPlmnId", true), ("PRINS is used on N32-f", true)], deed := "checks the serving PLMN ID of the token against the PLMN IDs of the N32-f context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextMayServeForTheCheck.watch : Watch contextMayServeForTheCheck where read := onOccasion "receives over N32-f a service request with an access token" contextMayServeForTheCheckCases

end FiveG.Security
