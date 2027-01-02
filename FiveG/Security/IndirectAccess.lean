import FiveG.Security.Events

/-! Client credentials assertions (33.501 13.3.8), and the authorization by tokens when an SCP stands between consumer and producer, in one network (13.4.1.3), when a UE moves between functions (13.4.1.4) and between networks (13.4.1.5).
An assertion is a token that the consumer signs itself. "The network of the consumer" is the source PLMN of 13.4.1.5, "the network of the producer" its target PLMN. That an assertion lives shorter than an access token is an expectation, not a demand.
The steps that 13.4.1.5 takes from 13.4.1.3 are the rules of 13.4.1.3; here are its differences. `TokenMessages.lean` has what an assertion itself shows. -/
namespace FiveG.Security

/-! ## Client credentials assertions (33.501 13.3.8) -/

def assertionHasItsSignatureCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["makes it a JSON Web Token", "signs it by RFC 7515 with its private key"] }]

/-- The consumer signs its assertion, a JSON Web Token, by JWS with its private key. -/
abbrev assertionHasItsSignature : Rule (SecurityStep "makes a client credentials assertion") where
  sources := [⟨"33.501", "13.3.8.1"⟩, ⟨"33.501", "13.3.8.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase assertionHasItsSignatureCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "makes it a JSON Web Token", done := true }
  broken := { roles := ["NF"], deed := "makes it a JSON Web Token", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionHasItsSignature.watch : Watch assertionHasItsSignature where read := onOccasion "makes a client credentials assertion" assertionHasItsSignatureCases

def assertionStaysInTheNetworkCases : List SecurityCase :=
  [{ who := ["NF"], no := ["a cross-certification is established between the two PLMNs"], deeds := ["relies on a client credentials assertion"] }]

/-- An assertion does not serve towards the home network, which cannot verify its signature, unless the two networks have a cross-certification. -/
abbrev assertionStaysInTheNetwork : Rule (SecurityStep "authenticates itself to a producer of another PLMN") where
  sources := [⟨"33.501", "13.3.8.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase assertionStaysInTheNetworkCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("a cross-certification is established between the two PLMNs", false)], deed := "relies on a client credentials assertion", done := false }
  broken := { roles := ["NF"], facts := [("a cross-certification is established between the two PLMNs", false)], deed := "relies on a client credentials assertion", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionStaysInTheNetwork.watch : Watch assertionStaysInTheNetwork where read := onOccasion "authenticates itself to a producer of another PLMN" assertionStaysInTheNetworkCases

def receiverVerifiesTheAssertionCases : List SecurityCase :=
  [{ who := ["NRF", "NF"], deeds := ["validates the signature of the JWS", "validates the expiration time (exp)", "checks that the audience claim matches its own type", "verifies that the NF instance ID is the one in the certificate used for signing"] }]

/-- The NRF or the producer validates the signature and the expiration time, and checks that the audience has its own type and that the NF instance ID is the one in the certificate that signed. -/
abbrev receiverVerifiesTheAssertion : Rule (SecurityStep "verifies a client credentials assertion") where
  sources := [⟨"33.501", "13.3.8.3"⟩]
  strength := .must
  actors := ["NRF", "NF"]
  applies x := x.inCase receiverVerifiesTheAssertionCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "validates the signature of the JWS", done := true }
  broken := { roles := ["NRF"], deed := "validates the signature of the JWS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receiverVerifiesTheAssertion.watch : Watch receiverVerifiesTheAssertion where read := onOccasion "verifies a client credentials assertion" receiverVerifiesTheAssertionCases

def nrfVerifiesTheTimeOfIssueCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["validates the timestamp (iat)"] }]

/-- The NRF validates the time of issue too. -/
abbrev nrfVerifiesTheTimeOfIssue : Rule (SecurityStep "verifies a client credentials assertion") where
  sources := [⟨"33.501", "13.3.8.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfVerifiesTheTimeOfIssueCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "validates the timestamp (iat)", done := true }
  broken := { roles := ["NRF"], deed := "validates the timestamp (iat)", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfVerifiesTheTimeOfIssue.watch : Watch nrfVerifiesTheTimeOfIssue where read := onOccasion "verifies a client credentials assertion" nrfVerifiesTheTimeOfIssueCases

def producerMayVerifyTheTimeOfIssueCases : List SecurityCase :=
  [{ who := ["NF"], so := ["it is the producer"], deeds := ["validates the timestamp (iat)"] }]

/-- A producer can do so. -/
abbrev producerMayVerifyTheTimeOfIssue : Rule (SecurityStep "verifies a client credentials assertion") where
  sources := [⟨"33.501", "13.3.8.3"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase producerMayVerifyTheTimeOfIssueCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("it is the producer", true)], deed := "validates the timestamp (iat)", done := true }
  broken := { roles := ["NF"], facts := [("it is the producer", true)], deed := "validates the timestamp (iat)", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerMayVerifyTheTimeOfIssue.watch : Watch producerMayVerifyTheTimeOfIssue where read := onOccasion "verifies a client credentials assertion" producerMayVerifyTheTimeOfIssueCases

/-! ## Consumer and producer behind an SCP, without delegated discovery (33.501 13.4.1.3.1) -/

def producerMayBeDiscoveredFirstCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["discovers the producer before it requests the authorization"] }]

/-- The consumer can discover the producer before it asks for the authorization. -/
abbrev producerMayBeDiscoveredFirst : Rule (SecurityStep "needs in indirect communication without delegated discovery an access token") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase producerMayBeDiscoveredFirstCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "discovers the producer before it requests the authorization", done := true }
  broken := { roles := ["NF"], deed := "discovers the producer before it requests the authorization", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerMayBeDiscoveredFirst.watch : Watch producerMayBeDiscoveredFirst where read := onOccasion "needs in indirect communication without delegated discovery an access token" producerMayBeDiscoveredFirstCases

def directTokenRequestFollowsItsProcedureCases : List SecurityCase :=
  [{ who := ["NF"], so := ["consumer and NRF are mutually authenticated at the transport layer"], deeds := ["performs the access token request of 13.4.1.1 with the NRF"] }]

/-- Where the transport layer authenticates the consumer and the NRF, they run the token request of 13.4.1.1. -/
abbrev directTokenRequestFollowsItsProcedure : Rule (SecurityStep "needs in indirect communication without delegated discovery an access token") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase directTokenRequestFollowsItsProcedureCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("consumer and NRF are mutually authenticated at the transport layer", true)], deed := "performs the access token request of 13.4.1.1 with the NRF", done := true }
  broken := { roles := ["NF"], facts := [("consumer and NRF are mutually authenticated at the transport layer", true)], deed := "performs the access token request of 13.4.1.1 with the NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directTokenRequestFollowsItsProcedure.watch : Watch directTokenRequestFollowsItsProcedure where read := onOccasion "needs in indirect communication without delegated discovery an access token" directTokenRequestFollowsItsProcedureCases

def knownProducerMayBeNamedCases : List SecurityCase :=
  [{ who := ["NF"], so := ["consumer and NRF are mutually authenticated at the transport layer", "it has already discovered the producer"], deeds := ["requests a token for the specific producer instance"] }]

/-- For a producer that it has discovered already, the consumer can ask for a token for this very instance. -/
abbrev knownProducerMayBeNamed : Rule (SecurityStep "needs in indirect communication without delegated discovery an access token") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase knownProducerMayBeNamedCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("consumer and NRF are mutually authenticated at the transport layer", true), ("it has already discovered the producer", true)], deed := "requests a token for the specific producer instance", done := true }
  broken := { roles := ["NF"], facts := [("consumer and NRF are mutually authenticated at the transport layer", true), ("it has already discovered the producer", true)], deed := "requests a token for the specific producer instance", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownProducerMayBeNamed.watch : Watch knownProducerMayBeNamed where read := onOccasion "needs in indirect communication without delegated discovery an access token" knownProducerMayBeNamedCases

def tokenRequestGoesThroughTheScpCases : List SecurityCase :=
  [{ who := ["NF"], no := ["consumer and NRF are mutually authenticated at the transport layer"], deeds := ["sends the access token request with the parameters of 13.4.1.1 to the SCP"] }]

/-- Otherwise the consumer sends the token request of 13.4.1.1 to the SCP. -/
abbrev tokenRequestGoesThroughTheScp : Rule (SecurityStep "needs in indirect communication without delegated discovery an access token") where
  sources := [⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase tokenRequestGoesThroughTheScpCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("consumer and NRF are mutually authenticated at the transport layer", false)], deed := "sends the access token request with the parameters of 13.4.1.1 to the SCP", done := true }
  broken := { roles := ["NF"], facts := [("consumer and NRF are mutually authenticated at the transport layer", false)], deed := "sends the access token request with the parameters of 13.4.1.1 to the SCP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenRequestGoesThroughTheScp.watch : Watch tokenRequestGoesThroughTheScp where read := onOccasion "needs in indirect communication without delegated discovery an access token" tokenRequestGoesThroughTheScpCases

def tokenRequestMayHaveAnAssertionCases : List SecurityCase :=
  [{ who := ["NF"], no := ["consumer and NRF are mutually authenticated at the transport layer"], deeds := ["includes its client credentials assertion in the access token request"] }]

/-- This request can have the assertion of the consumer. -/
abbrev tokenRequestMayHaveAnAssertion : Rule (SecurityStep "needs in indirect communication without delegated discovery an access token") where
  sources := [⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase tokenRequestMayHaveAnAssertionCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("consumer and NRF are mutually authenticated at the transport layer", false)], deed := "includes its client credentials assertion in the access token request", done := true }
  broken := { roles := ["NF"], facts := [("consumer and NRF are mutually authenticated at the transport layer", false)], deed := "includes its client credentials assertion in the access token request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenRequestMayHaveAnAssertion.watch : Watch tokenRequestMayHaveAnAssertion where read := onOccasion "needs in indirect communication without delegated discovery an access token" tokenRequestMayHaveAnAssertionCases

def assertionForTheNrfNamesItCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the access token request has its client credentials assertion"], no := ["consumer and NRF are mutually authenticated at the transport layer"], deeds := ["has the NF type NRF in the audience of the assertion"] }]

/-- The audience of that assertion has the type NRF. -/
abbrev assertionForTheNrfNamesIt : Rule (SecurityStep "needs in indirect communication without delegated discovery an access token") where
  sources := [⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase assertionForTheNrfNamesItCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the access token request has its client credentials assertion", true), ("consumer and NRF are mutually authenticated at the transport layer", false)], deed := "has the NF type NRF in the audience of the assertion", done := true }
  broken := { roles := ["NF"], facts := [("the access token request has its client credentials assertion", true), ("consumer and NRF are mutually authenticated at the transport layer", false)], deed := "has the NF type NRF in the audience of the assertion", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionForTheNrfNamesIt.watch : Watch assertionForTheNrfNamesIt where read := onOccasion "needs in indirect communication without delegated discovery an access token" assertionForTheNrfNamesItCases

def producerIsDiscoveredThroughTheScpCases : List SecurityCase :=
  [{ who := ["NF"], no := ["cached data of the producer are available"], deeds := ["discovers the producer via the SCP"] }]

/-- Without data in its cache, the consumer discovers the producer through the SCP. -/
abbrev producerIsDiscoveredThroughTheScp : Rule (SecurityStep "sends through the SCP a service request without delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerIsDiscoveredThroughTheScpCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("cached data of the producer are available", false)], deed := "discovers the producer via the SCP", done := true }
  broken := { roles := ["NF"], facts := [("cached data of the producer are available", false)], deed := "discovers the producer via the SCP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerIsDiscoveredThroughTheScp.watch : Watch producerIsDiscoveredThroughTheScp where read := onOccasion "sends through the SCP a service request without delegated discovery" producerIsDiscoveredThroughTheScpCases

def indirectRequestHasTheTokenCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["sends the service request to the SCP", "includes the access token that it received"] }]

/-- The service request to the SCP has the token that the consumer received. -/
abbrev indirectRequestHasTheToken : Rule (SecurityStep "sends through the SCP a service request without delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase indirectRequestHasTheTokenCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "sends the service request to the SCP", done := true }
  broken := { roles := ["NF"], deed := "sends the service request to the SCP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indirectRequestHasTheToken.watch : Watch indirectRequestHasTheToken where read := onOccasion "sends through the SCP a service request without delegated discovery" indirectRequestHasTheTokenCases

def indirectRequestMayHaveAnAssertionCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["includes its client credentials assertion"] }]

/-- It can have the assertion of the consumer. -/
abbrev indirectRequestMayHaveAnAssertion : Rule (SecurityStep "sends through the SCP a service request without delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase indirectRequestMayHaveAnAssertionCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "includes its client credentials assertion", done := true }
  broken := { roles := ["NF"], deed := "includes its client credentials assertion", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indirectRequestMayHaveAnAssertion.watch : Watch indirectRequestMayHaveAnAssertion where read := onOccasion "sends through the SCP a service request without delegated discovery" indirectRequestMayHaveAnAssertionCases

def assertionNamesItsReadersCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the request has its client credentials assertion"], deeds := ["has the NF type of the producer in the audience of the assertion"] },
   { who := ["NF"], so := ["the request has its client credentials assertion", "it allows the SCP to reselect the producer"], deeds := ["has the NF type NRF in the audience of the assertion"] }]

/-- The audience of this assertion has the type of the producer, and NRF too if the SCP may choose another producer. -/
abbrev assertionNamesItsReaders : Rule (SecurityStep "sends through the SCP a service request without delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase assertionNamesItsReadersCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the request has its client credentials assertion", true)], deed := "has the NF type of the producer in the audience of the assertion", done := true }
  broken := { roles := ["NF"], facts := [("the request has its client credentials assertion", true)], deed := "has the NF type of the producer in the audience of the assertion", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionNamesItsReaders.watch : Watch assertionNamesItsReaders where read := onOccasion "sends through the SCP a service request without delegated discovery" assertionNamesItsReadersCases

/-! ## With delegated discovery (33.501 13.4.1.3.2) -/

def delegatedRequestGoesToTheScpCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["sends the service request to the SCP"] }]

/-- The consumer sends its service request to the SCP. -/
abbrev delegatedRequestGoesToTheScp : Rule (SecurityStep "sends through the SCP a service request with delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase delegatedRequestGoesToTheScpCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "sends the service request to the SCP", done := true }
  broken := { roles := ["NF"], deed := "sends the service request to the SCP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegatedRequestGoesToTheScp.watch : Watch delegatedRequestGoesToTheScp where read := onOccasion "sends through the SCP a service request with delegated discovery" delegatedRequestGoesToTheScpCases

def delegatedRequestMayHaveMoreCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["includes its client credentials assertion"] },
   { who := ["NF"], so := ["it received an access token in a previous service response"], deeds := ["includes the access token"] },
   { who := ["NF"], so := ["the access token received before has expired"], deeds := ["includes discovery parameters"] }]

/-- The request can have the assertion of the consumer, a token that came with an earlier service response, and, when that token has expired, the discovery parameters of 29.500. -/
abbrev delegatedRequestMayHaveMore : Rule (SecurityStep "sends through the SCP a service request with delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase delegatedRequestMayHaveMoreCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "includes its client credentials assertion", done := true }
  broken := { roles := ["NF"], deed := "includes its client credentials assertion", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegatedRequestMayHaveMore.watch : Watch delegatedRequestMayHaveMore where read := onOccasion "sends through the SCP a service request with delegated discovery" delegatedRequestMayHaveMoreCases

def delegatedAssertionNamesBothReadersCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the request has its client credentials assertion"], deeds := ["has the NF type NRF in the audience of the assertion", "has the NF type of the producer in the audience of the assertion"] }]

/-- The audience of the assertion has the type NRF and the type of the producer. -/
abbrev delegatedAssertionNamesBothReaders : Rule (SecurityStep "sends through the SCP a service request with delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase delegatedAssertionNamesBothReadersCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the request has its client credentials assertion", true)], deed := "has the NF type NRF in the audience of the assertion", done := true }
  broken := { roles := ["NF"], facts := [("the request has its client credentials assertion", true)], deed := "has the NF type NRF in the audience of the assertion", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegatedAssertionNamesBothReaders.watch : Watch delegatedAssertionNamesBothReaders where read := onOccasion "sends through the SCP a service request with delegated discovery" delegatedAssertionNamesBothReadersCases

/-! ## What the SCP does (33.501 13.4.1.3) -/

def scpForwardsTheTokenRequestCases : List SecurityCase :=
  [{ who := ["SCP"], deeds := ["forwards the access token request to the NRF"] }]

/-- The SCP forwards the token request to the NRF. -/
abbrev scpForwardsTheTokenRequest : Rule (SecurityStep "receives from a consumer an access token request for the NRF") where
  sources := [⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.inCase scpForwardsTheTokenRequestCases
  demands x := x.done = true
  respected := { roles := ["SCP"], deed := "forwards the access token request to the NRF", done := true }
  broken := { roles := ["SCP"], deed := "forwards the access token request to the NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpForwardsTheTokenRequest.watch : Watch scpForwardsTheTokenRequest where read := onOccasion "receives from a consumer an access token request for the NRF" scpForwardsTheTokenRequestCases

def scpForwardsTheServiceRequestCases : List SecurityCase :=
  [{ who := ["SCP"], deeds := ["forwards the service request to the producer", "includes the access token received from the consumer"] },
   { who := ["SCP"], so := ["consumer and NRF are mutually authenticated at the transport layer"], deeds := ["selects a producer instance", "modifies the API root of the request"] }]

/-- The SCP forwards the service request with the token to a producer. It selects the instance, and changes the API root for it. -/
abbrev scpForwardsTheServiceRequest : Rule (SecurityStep "receives from a consumer a service request without delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.inCase scpForwardsTheServiceRequestCases
  demands x := x.done = true
  respected := { roles := ["SCP"], deed := "forwards the service request to the producer", done := true }
  broken := { roles := ["SCP"], deed := "forwards the service request to the producer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpForwardsTheServiceRequest.watch : Watch scpForwardsTheServiceRequest where read := onOccasion "receives from a consumer a service request without delegated discovery" scpForwardsTheServiceRequestCases

def scpMayDiscoverTheProducerCases : List SecurityCase :=
  [{ who := ["SCP"], deeds := ["performs a service discovery with the NRF"] },
   { who := ["SCP"], so := ["the consumer included an access token"], deeds := ["reuses this access token"] },
   { who := ["SCP"], so := ["it has a cached access token that was granted"], deeds := ["reuses this access token"] }]

/-- The SCP can discover the producer with the NRF, and use again a token that the consumer gave or one that it has in its cache. -/
abbrev scpMayDiscoverTheProducer : Rule (SecurityStep "receives from a consumer a service request with delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.inCase scpMayDiscoverTheProducerCases
  demands x := x.done = true
  respected := { roles := ["SCP"], deed := "performs a service discovery with the NRF", done := true }
  broken := { roles := ["SCP"], deed := "performs a service discovery with the NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayDiscoverTheProducer.watch : Watch scpMayDiscoverTheProducer where read := onOccasion "receives from a consumer a service request with delegated discovery" scpMayDiscoverTheProducerCases

def scpRequestsATokenCases : List SecurityCase :=
  [{ who := ["SCP"], no := ["it reuses an access token of the consumer or of its cache"], deeds := ["sends an access token request with the parameters of 13.4.1.1 to the NRF"] }]

/-- Otherwise it asks the NRF for one, with the parameters of 13.4.1.1. -/
abbrev scpRequestsAToken : Rule (SecurityStep "receives from a consumer a service request with delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.inCase scpRequestsATokenCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("it reuses an access token of the consumer or of its cache", false)], deed := "sends an access token request with the parameters of 13.4.1.1 to the NRF", done := true }
  broken := { roles := ["SCP"], facts := [("it reuses an access token of the consumer or of its cache", false)], deed := "sends an access token request with the parameters of 13.4.1.1 to the NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpRequestsAToken.watch : Watch scpRequestsAToken where read := onOccasion "receives from a consumer a service request with delegated discovery" scpRequestsATokenCases

def scpSendsTheTokenOnCases : List SecurityCase :=
  [{ who := ["SCP"], deeds := ["sends the service request to the producer", "includes an access token in this request"] }]

/-- It sends the service request to the producer with a token, from the consumer, from the NRF or from its cache. -/
abbrev scpSendsTheTokenOn : Rule (SecurityStep "receives from a consumer a service request with delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.inCase scpSendsTheTokenOnCases
  demands x := x.done = true
  respected := { roles := ["SCP"], deed := "sends the service request to the producer", done := true }
  broken := { roles := ["SCP"], deed := "sends the service request to the producer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpSendsTheTokenOn.watch : Watch scpSendsTheTokenOn where read := onOccasion "receives from a consumer a service request with delegated discovery" scpSendsTheTokenOnCases

def scpMayPassTheAssertionOnCases : List SecurityCase :=
  [{ who := ["SCP"], so := ["it received the client credentials assertion of the consumer"], deeds := ["includes the assertion of the consumer in the forwarded request"] }]

/-- The assertion that the consumer gave can go with the request to the NRF. -/
abbrev scpMayPassTheAssertionOn : Rule (SecurityStep "receives from a consumer an access token request for the NRF") where
  sources := [⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.inCase scpMayPassTheAssertionOnCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("it received the client credentials assertion of the consumer", true)], deed := "includes the assertion of the consumer in the forwarded request", done := true }
  broken := { roles := ["SCP"], facts := [("it received the client credentials assertion of the consumer", true)], deed := "includes the assertion of the consumer in the forwarded request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayPassTheAssertionOn.watch : Watch scpMayPassTheAssertionOn where read := onOccasion "receives from a consumer an access token request for the NRF" scpMayPassTheAssertionOnCases
/-- It can go with the service request to the producer. -/
abbrev scpMayPassTheAssertionWithTheService : Rule (SecurityStep "receives from a consumer a service request without delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.inCase scpMayPassTheAssertionOnCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("it received the client credentials assertion of the consumer", true)], deed := "includes the assertion of the consumer in the forwarded request", done := true }
  broken := { roles := ["SCP"], facts := [("it received the client credentials assertion of the consumer", true)], deed := "includes the assertion of the consumer in the forwarded request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayPassTheAssertionWithTheService.watch : Watch scpMayPassTheAssertionWithTheService where read := onOccasion "receives from a consumer a service request without delegated discovery" scpMayPassTheAssertionOnCases

def scpMayPassTheDelegatedAssertionCases : List SecurityCase :=
  [{ who := ["SCP"], so := ["it received the client credentials assertion of the consumer"], no := ["it reuses an access token of the consumer or of its cache"], deeds := ["includes the assertion of the consumer in the access token request"] },
   { who := ["SCP"], so := ["it received the client credentials assertion of the consumer"], deeds := ["includes the assertion of the consumer in the service request"] }]

/-- With delegated discovery it can go with both, the token request and the service request. -/
abbrev scpMayPassTheDelegatedAssertion : Rule (SecurityStep "receives from a consumer a service request with delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.inCase scpMayPassTheDelegatedAssertionCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("it received the client credentials assertion of the consumer", true), ("it reuses an access token of the consumer or of its cache", false)], deed := "includes the assertion of the consumer in the access token request", done := true }
  broken := { roles := ["SCP"], facts := [("it received the client credentials assertion of the consumer", true), ("it reuses an access token of the consumer or of its cache", false)], deed := "includes the assertion of the consumer in the access token request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayPassTheDelegatedAssertion.watch : Watch scpMayPassTheDelegatedAssertion where read := onOccasion "receives from a consumer a service request with delegated discovery" scpMayPassTheDelegatedAssertionCases

def scpReturnsTheTokenCases : List SecurityCase :=
  [{ who := ["SCP"], deeds := ["forwards the access token response with the token to the consumer"] }]

/-- The SCP forwards the response of the NRF, with the token, to the consumer. -/
abbrev scpReturnsTheToken : Rule (SecurityStep "receives an access token response for a consumer without delegated discovery") where
  sources := [⟨"33.501", "13.4.1.3.1.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.inCase scpReturnsTheTokenCases
  demands x := x.done = true
  respected := { roles := ["SCP"], deed := "forwards the access token response with the token to the consumer", done := true }
  broken := { roles := ["SCP"], deed := "forwards the access token response with the token to the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpReturnsTheToken.watch : Watch scpReturnsTheToken where read := onOccasion "receives an access token response for a consumer without delegated discovery" scpReturnsTheTokenCases

def scpReturnsTheResponseCases : List SecurityCase :=
  [{ who := ["SCP"], deeds := ["forwards the service response to the consumer"] },
   { who := ["SCP"], so := ["it modified the API root of the request"], deeds := ["reverses the modification of the API root"] }]

/-- It forwards the service response; where it had changed the API root, it changes it back. -/
abbrev scpReturnsTheResponse : Rule (SecurityStep "receives a service response for a consumer") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩, ⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.inCase scpReturnsTheResponseCases
  demands x := x.done = true
  respected := { roles := ["SCP"], deed := "forwards the service response to the consumer", done := true }
  broken := { roles := ["SCP"], deed := "forwards the service response to the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpReturnsTheResponse.watch : Watch scpReturnsTheResponse where read := onOccasion "receives a service response for a consumer" scpReturnsTheResponseCases

def scpMayGiveTheTokenCases : List SecurityCase :=
  [{ who := ["SCP"], so := ["the request was with delegated discovery"], deeds := ["includes the access token in the service response"] }]

/-- With delegated discovery, the response can have the access token, for later requests. -/
abbrev scpMayGiveTheToken : Rule (SecurityStep "receives a service response for a consumer") where
  sources := [⟨"33.501", "13.4.1.3.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.inCase scpMayGiveTheTokenCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("the request was with delegated discovery", true)], deed := "includes the access token in the service response", done := true }
  broken := { roles := ["SCP"], facts := [("the request was with delegated discovery", true)], deed := "includes the access token in the service response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayGiveTheToken.watch : Watch scpMayGiveTheToken where read := onOccasion "receives a service response for a consumer" scpMayGiveTheTokenCases

/-! ## What the NRF and the producer do (33.501 13.4.1.3) -/

def nrfAuthenticatesThroughTheScpCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["authenticates the consumer by one of the methods of 13.3.1.2"] }]

/-- The NRF authenticates the consumer by one of the ways of 13.3.1.2. -/
abbrev nrfAuthenticatesThroughTheScp : Rule (SecurityStep "receives an access token request through an SCP") where
  sources := [⟨"33.501", "13.4.1.3.1.2"⟩, ⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfAuthenticatesThroughTheScpCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "authenticates the consumer by one of the methods of 13.3.1.2", done := true }
  broken := { roles := ["NRF"], deed := "authenticates the consumer by one of the methods of 13.3.1.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfAuthenticatesThroughTheScp.watch : Watch nrfAuthenticatesThroughTheScp where read := onOccasion "receives an access token request through an SCP" nrfAuthenticatesThroughTheScpCases

def nrfIssuesThroughTheScpCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the consumer is authenticated with success", "the consumer is authorized by the policy of the NRF"], deeds := ["issues an access token by 13.4.1.1", "uses the NF instance ID of the consumer as the subject of the token", "sends the token to the SCP in the access token response"] }]

/-- A consumer that is authenticated, and authorized by the policy of the NRF, gets a token by 13.4.1.1, whose subject is the NF instance ID of the consumer. The token goes to the SCP. -/
abbrev nrfIssuesThroughTheScp : Rule (SecurityStep "receives an access token request through an SCP") where
  sources := [⟨"33.501", "13.4.1.3.1.2"⟩, ⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfIssuesThroughTheScpCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the consumer is authenticated with success", true), ("the consumer is authorized by the policy of the NRF", true)], deed := "issues an access token by 13.4.1.1", done := true }
  broken := { roles := ["NRF"], facts := [("the consumer is authenticated with success", true), ("the consumer is authorized by the policy of the NRF", true)], deed := "issues an access token by 13.4.1.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfIssuesThroughTheScp.watch : Watch nrfIssuesThroughTheScp where read := onOccasion "receives an access token request through an SCP" nrfIssuesThroughTheScpCases

def nrfNeedsBothConditionsCases : List SecurityCase :=
  [{ who := ["NRF"], no := ["the consumer is authenticated with success"], deeds := ["issues an access token by 13.4.1.1"] },
   { who := ["NRF"], no := ["the consumer is authorized by the policy of the NRF"], deeds := ["issues an access token by 13.4.1.1"] }]

/-- If one of the two fails, no token is issued. -/
abbrev nrfNeedsBothConditions : Rule (SecurityStep "receives an access token request through an SCP") where
  sources := [⟨"33.501", "13.4.1.3.1.2"⟩, ⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfNeedsBothConditionsCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("the consumer is authenticated with success", false)], deed := "issues an access token by 13.4.1.1", done := false }
  broken := { roles := ["NRF"], facts := [("the consumer is authenticated with success", false)], deed := "issues an access token by 13.4.1.1", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfNeedsBothConditions.watch : Watch nrfNeedsBothConditions where read := onOccasion "receives an access token request through an SCP" nrfNeedsBothConditionsCases

def producerAuthenticatesThroughTheScpCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["authenticates the consumer by one of the methods of 13.3.2.2"] },
   { who := ["NF"], so := ["the consumer is authenticated with success"], deeds := ["validates the access token by 13.4.1.1"] }]

/-- The producer authenticates the consumer by one of the ways of 13.3.2.2, and then validates the token by 13.4.1.1, with its signature and its scope. -/
abbrev producerAuthenticatesThroughTheScp : Rule (SecurityStep "receives through an SCP a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩, ⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerAuthenticatesThroughTheScpCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "authenticates the consumer by one of the methods of 13.3.2.2", done := true }
  broken := { roles := ["NF"], deed := "authenticates the consumer by one of the methods of 13.3.2.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerAuthenticatesThroughTheScp.watch : Watch producerAuthenticatesThroughTheScp where read := onOccasion "receives through an SCP a service request with an access token" producerAuthenticatesThroughTheScpCases

def producerServesThroughTheScpCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the consumer is authenticated with success", "the validation of the access token is successful"], deeds := ["processes the service request", "sends the service response to the SCP"] }]

/-- With a valid token, it processes the request and sends its response to the SCP. -/
abbrev producerServesThroughTheScp : Rule (SecurityStep "receives through an SCP a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩, ⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerServesThroughTheScpCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the consumer is authenticated with success", true), ("the validation of the access token is successful", true)], deed := "processes the service request", done := true }
  broken := { roles := ["NF"], facts := [("the consumer is authenticated with success", true), ("the validation of the access token is successful", true)], deed := "processes the service request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerServesThroughTheScp.watch : Watch producerServesThroughTheScp where read := onOccasion "receives through an SCP a service request with an access token" producerServesThroughTheScpCases

def producerNeedsBothChecksCases : List SecurityCase :=
  [{ who := ["NF"], no := ["the consumer is authenticated with success"], deeds := ["processes the service request"] },
   { who := ["NF"], no := ["the validation of the access token is successful"], deeds := ["processes the service request"] }]

/-- If the authentication or the validation fails, it does not process the request. -/
abbrev producerNeedsBothChecks : Rule (SecurityStep "receives through an SCP a service request with an access token") where
  sources := [⟨"33.501", "13.4.1.3.1.1"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩, ⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerNeedsBothChecksCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("the consumer is authenticated with success", false)], deed := "processes the service request", done := false }
  broken := { roles := ["NF"], facts := [("the consumer is authenticated with success", false)], deed := "processes the service request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerNeedsBothChecks.watch : Watch producerNeedsBothChecks where read := onOccasion "receives through an SCP a service request with an access token" producerNeedsBothChecksCases

/-! ## Mobility between functions (33.501 13.4.1.4) -/

def subscriptionsMoveWithTheContextCases : List SecurityCase :=
  [{ who := ["AMF", "NWDAF"], deeds := ["transfers the subscriptions to the target NF as part of the context transfer"] }]

/-- When an AMF or an NWDAF gives way to another, its subscriptions go to the other in the transfer of the context. -/
abbrev subscriptionsMoveWithTheContext : Rule (SecurityStep "transfers a subscription to another NF of its type with the context of a UE") where
  sources := [⟨"33.501", "13.4.1.4"⟩]
  strength := .must
  actors := ["AMF", "NWDAF"]
  applies x := x.inCase subscriptionsMoveWithTheContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "transfers the subscriptions to the target NF as part of the context transfer", done := true }
  broken := { roles := ["AMF"], deed := "transfers the subscriptions to the target NF as part of the context transfer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionsMoveWithTheContext.watch : Watch subscriptionsMoveWithTheContext where read := onOccasion "transfers a subscription to another NF of its type with the context of a UE" subscriptionsMoveWithTheContextCases

def tokenMayMoveWithTheSubscriptionCases : List SecurityCase :=
  [{ who := ["AMF", "NWDAF"], deeds := ["stores the access token along with the created subscription", "forwards the access token to the target NF in the context transfer"] }]

/-- The source can store the token with the subscription that it created, and give it to the target with the context. -/
abbrev tokenMayMoveWithTheSubscription : Rule (SecurityStep "transfers a subscription to another NF of its type with the context of a UE") where
  sources := [⟨"33.501", "13.4.1.4"⟩]
  strength := .may
  actors := ["AMF", "NWDAF"]
  applies x := x.inCase tokenMayMoveWithTheSubscriptionCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "stores the access token along with the created subscription", done := true }
  broken := { roles := ["AMF"], deed := "stores the access token along with the created subscription", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenMayMoveWithTheSubscription.watch : Watch tokenMayMoveWithTheSubscription where read := onOccasion "transfers a subscription to another NF of its type with the context of a UE" tokenMayMoveWithTheSubscriptionCases

def targetAuthorizesTheSubscriptionCases : List SecurityCase :=
  [{ who := ["AMF", "NWDAF"], deeds := ["authorizes the subscription by its local policy"] }]

/-- The target authorizes the subscription by its local policy. -/
abbrev targetAuthorizesTheSubscription : Rule (SecurityStep "receives a subscription from another NF of its type in a context transfer") where
  sources := [⟨"33.501", "13.4.1.4"⟩]
  strength := .must
  actors := ["AMF", "NWDAF"]
  applies x := x.inCase targetAuthorizesTheSubscriptionCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "authorizes the subscription by its local policy", done := true }
  broken := { roles := ["AMF"], deed := "authorizes the subscription by its local policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAuthorizesTheSubscription.watch : Watch targetAuthorizesTheSubscription where read := onOccasion "receives a subscription from another NF of its type in a context transfer" targetAuthorizesTheSubscriptionCases

def targetMayUseTheTokenCases : List SecurityCase :=
  [{ who := ["AMF", "NWDAF"], so := ["it received an access token from the source NF"], deeds := ["uses the access token received from the source NF to authorize the subscription"] }]

/-- It can use the token of the source for that. -/
abbrev targetMayUseTheToken : Rule (SecurityStep "receives a subscription from another NF of its type in a context transfer") where
  sources := [⟨"33.501", "13.4.1.4"⟩]
  strength := .may
  actors := ["AMF", "NWDAF"]
  applies x := x.inCase targetMayUseTheTokenCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it received an access token from the source NF", true)], deed := "uses the access token received from the source NF to authorize the subscription", done := true }
  broken := { roles := ["AMF"], facts := [("it received an access token from the source NF", true)], deed := "uses the access token received from the source NF to authorize the subscription", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetMayUseTheToken.watch : Watch targetMayUseTheToken where read := onOccasion "receives a subscription from another NF of its type in a context transfer" targetMayUseTheTokenCases

/-! ## Between networks (33.501 13.4.1.5) -/

def sourceNrfForwardsTheRequestCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["it is in the PLMN of the consumer"], deeds := ["forwards the access token request to an NRF in the PLMN of the producer, via the SEPPs of both PLMNs"] }]

/-- The NRF in the network of the consumer forwards the token request to an NRF in that of the producer, through the SEPPs of both. -/
abbrev sourceNrfForwardsTheRequest : Rule (SecurityStep "receives in indirect communication an access token request for a producer of another PLMN") where
  sources := [⟨"33.501", "13.4.1.5.2.2"⟩, ⟨"33.501", "13.4.1.5.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase sourceNrfForwardsTheRequestCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("it is in the PLMN of the consumer", true)], deed := "forwards the access token request to an NRF in the PLMN of the producer, via the SEPPs of both PLMNs", done := true }
  broken := { roles := ["NRF"], facts := [("it is in the PLMN of the consumer", true)], deed := "forwards the access token request to an NRF in the PLMN of the producer, via the SEPPs of both PLMNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceNrfForwardsTheRequest.watch : Watch sourceNrfForwardsTheRequest where read := onOccasion "receives in indirect communication an access token request for a producer of another PLMN" sourceNrfForwardsTheRequestCases

def sourceNrfDoesNotAuthorizeCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["it is in the PLMN of the consumer"], deeds := ["performs the authorization of the consumer"] }]

/-- It does not authorize the consumer itself. -/
abbrev sourceNrfDoesNotAuthorize : Rule (SecurityStep "receives in indirect communication an access token request for a producer of another PLMN") where
  sources := [⟨"33.501", "13.4.1.5.2.2"⟩, ⟨"33.501", "13.4.1.5.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase sourceNrfDoesNotAuthorizeCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("it is in the PLMN of the consumer", true)], deed := "performs the authorization of the consumer", done := false }
  broken := { roles := ["NRF"], facts := [("it is in the PLMN of the consumer", true)], deed := "performs the authorization of the consumer", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceNrfDoesNotAuthorize.watch : Watch sourceNrfDoesNotAuthorize where read := onOccasion "receives in indirect communication an access token request for a producer of another PLMN" sourceNrfDoesNotAuthorizeCases

def targetNrfAuthorizesCases : List SecurityCase :=
  [{ who := ["NRF"], no := ["it is in the PLMN of the consumer"], deeds := ["authorizes the consumer as 13.4.1.2.2 describes for the hNRF"] }]

/-- The NRF in the network of the producer does, as 13.4.1.2.2 says of the hNRF. -/
abbrev targetNrfAuthorizes : Rule (SecurityStep "receives in indirect communication an access token request for a producer of another PLMN") where
  sources := [⟨"33.501", "13.4.1.5.2.2"⟩, ⟨"33.501", "13.4.1.5.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase targetNrfAuthorizesCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("it is in the PLMN of the consumer", false)], deed := "authorizes the consumer as 13.4.1.2.2 describes for the hNRF", done := true }
  broken := { roles := ["NRF"], facts := [("it is in the PLMN of the consumer", false)], deed := "authorizes the consumer as 13.4.1.2.2 describes for the hNRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetNrfAuthorizes.watch : Watch targetNrfAuthorizes where read := onOccasion "receives in indirect communication an access token request for a producer of another PLMN" targetNrfAuthorizesCases

def sourceScpReachesTheProducerCases : List SecurityCase :=
  [{ who := ["SCP"], so := ["it is in the PLMN of the consumer", "the producer is selected in the PLMN of the consumer"], no := ["consumer and NRF are mutually authenticated at the transport layer"], deeds := ["sends an access token request to the PLMN of the producer"] },
   { who := ["SCP"], so := ["it is in the PLMN of the consumer", "the producer is selected in the PLMN of the consumer"], deeds := ["forwards the service request to the selected producer in the other PLMN"] }]

/-- When the producer is selected in the network of the consumer, the SCP there asks the other network for the token, unless the consumer asks the NRF itself over a connection of its own, and forwards the service request to the producer selected there. -/
abbrev sourceScpReachesTheProducer : Rule (SecurityStep "handles in indirect communication a service request for a producer of another PLMN") where
  sources := [⟨"33.501", "13.4.1.5.2.1"⟩, ⟨"33.501", "13.4.1.5.2.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.inCase sourceScpReachesTheProducerCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("it is in the PLMN of the consumer", true), ("the producer is selected in the PLMN of the consumer", true), ("consumer and NRF are mutually authenticated at the transport layer", false)], deed := "sends an access token request to the PLMN of the producer", done := true }
  broken := { roles := ["SCP"], facts := [("it is in the PLMN of the consumer", true), ("the producer is selected in the PLMN of the consumer", true), ("consumer and NRF are mutually authenticated at the transport layer", false)], deed := "sends an access token request to the PLMN of the producer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceScpReachesTheProducer.watch : Watch sourceScpReachesTheProducer where read := onOccasion "handles in indirect communication a service request for a producer of another PLMN" sourceScpReachesTheProducerCases

def scpsPassTheRequestOnCases : List SecurityCase :=
  [{ who := ["SCP"], so := ["it is in the PLMN of the consumer", "delegated discovery is used"], no := ["the producer is selected in the PLMN of the consumer"], deeds := ["passes the service request towards the SCP of the other PLMN via the SEPPs of both PLMNs", "passes the service response to the consumer"] },
   { who := ["SCP"], so := ["delegated discovery is used"], no := ["it is in the PLMN of the consumer", "the producer is selected in the PLMN of the consumer"], deeds := ["sends the service response towards the SCP of the other PLMN via the SEPPs of both PLMNs"] }]

/-- When discovery is delegated and the selection is in the network of the producer, request and response pass between the consumer and the SCP of that network, through the SCP of the consumer and the SEPPs of both networks. -/
abbrev scpsPassTheRequestOn : Rule (SecurityStep "handles in indirect communication a service request for a producer of another PLMN") where
  sources := [⟨"33.501", "13.4.1.5.3.3"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.inCase scpsPassTheRequestOnCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("it is in the PLMN of the consumer", true), ("delegated discovery is used", true), ("the producer is selected in the PLMN of the consumer", false)], deed := "passes the service request towards the SCP of the other PLMN via the SEPPs of both PLMNs", done := true }
  broken := { roles := ["SCP"], facts := [("it is in the PLMN of the consumer", true), ("delegated discovery is used", true), ("the producer is selected in the PLMN of the consumer", false)], deed := "passes the service request towards the SCP of the other PLMN via the SEPPs of both PLMNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpsPassTheRequestOn.watch : Watch scpsPassTheRequestOn where read := onOccasion "handles in indirect communication a service request for a producer of another PLMN" scpsPassTheRequestOnCases

end FiveG.Security
