import FiveG.Security.Pairs

/-! Network automation: access to data by way of the DCCF and of the MFAF, protection of the data between functions and with an AF, the consent of the users, and the exchange of analytics between two networks (33.501 X.2 to X.8). A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds.
The consumer is the function for which data are collected, such as an NWDAF; the producer is the function that has them. An NRF of Release 16 or earlier knows the DCCF only, and so does such a producer: the demands that they cannot meet are not made of them. An NWDAF, a DCCF or an AF that acts as a consumer or a producer also takes the role NF -/
namespace FiveG.Security

/-! ## Data by way of the DCCF (33.501 X.2, X.3) -/

def consumerAsksTheDccfCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["asks the NRF for an access token for the services of the DCCF", "sends the DCCF a service request with this access token", "generates a CCA as 13.3.8 says", "includes this CCA in the request to the DCCF"] }]

/-- The consumer gets from the NRF an access token for the services of the DCCF, and then asks the DCCF with this token. It also generates a CCA, as 13.3.8 says, and puts it in the request, so that the producers can authenticate it. -/
abbrev consumerAsksTheDccf : Rule (SecurityStep "wants data of a producer by way of the DCCF") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase consumerAsksTheDccfCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "asks the NRF for an access token for the services of the DCCF", done := true }
  broken := { roles := ["NF"], deed := "asks the NRF for an access token for the services of the DCCF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerAsksTheDccf.watch : Watch consumerAsksTheDccf where read := onOccasion "wants data of a producer by way of the DCCF" consumerAsksTheDccfCases

def nrfGivesTheTokenForTheProxyCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["verifies the request"] },
   { who := ["NRF"], so := ["the verification succeeds"], deeds := ["generates the access token", "sends the access token to the function that asked"] }]

/-- The NRF verifies the request, of a consumer for the DCCF or of the DCCF for the MFAF, and after that generates the token and sends it to the function that asked. -/
abbrev nrfGivesTheTokenForTheProxy : Rule (SecurityStep "is asked for an access token for the services of the DCCF or of the MFAF") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfGivesTheTokenForTheProxyCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "verifies the request", done := true }
  broken := { roles := ["NRF"], deed := "verifies the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfGivesTheTokenForTheProxy.watch : Watch nrfGivesTheTokenForTheProxy where read := onOccasion "is asked for an access token for the services of the DCCF or of the MFAF" nrfGivesTheTokenForTheProxyCases

def nrfGivesNoTokenForTheProxyCases : List SecurityCase :=
  [{ who := ["NRF"], no := ["the verification succeeds"], deeds := ["generates the access token", "sends the access token to the function that asked"] }]

/-- It gives no token when its verification fails. -/
abbrev nrfGivesNoTokenForTheProxy : Rule (SecurityStep "is asked for an access token for the services of the DCCF or of the MFAF") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfGivesNoTokenForTheProxyCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("the verification succeeds", false)], deed := "generates the access token", done := false }
  broken := { roles := ["NRF"], facts := [("the verification succeeds", false)], deed := "generates the access token", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfGivesNoTokenForTheProxy.watch : Watch nrfGivesNoTokenForTheProxy where read := onOccasion "is asked for an access token for the services of the DCCF or of the MFAF" nrfGivesNoTokenForTheProxyCases

def dccfChecksTheConsumerCases : List SecurityCase :=
  [{ who := ["DCCF"], deeds := ["verifies that the access token is valid"] },
   { who := ["DCCF"], so := ["the access token is valid"], deeds := ["executes the service"] },
   { who := ["DCCF"], so := ["the NRF does not support the authorization of the source NF for data access via the DCCF"], deeds := ["authorizes the data access of the consumer itself"] }]

/-- The DCCF verifies the access token of the consumer, and executes the service when it is valid. Where the NRF cannot authorize the source function for access by way of the DCCF, the DCCF itself authorizes the access of the consumer to the data. -/
abbrev dccfChecksTheConsumer : Rule (SecurityStep "receives a service request of a consumer with an access token") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["DCCF"]
  applies x := x.inCase dccfChecksTheConsumerCases
  demands x := x.done = true
  respected := { roles := ["DCCF"], deed := "verifies that the access token is valid", done := true }
  broken := { roles := ["DCCF"], deed := "verifies that the access token is valid", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dccfChecksTheConsumer.watch : Watch dccfChecksTheConsumer where read := onOccasion "receives a service request of a consumer with an access token" dccfChecksTheConsumerCases

def dccfServesNoInvalidTokenCases : List SecurityCase :=
  [{ who := ["DCCF"], no := ["the access token is valid"], deeds := ["executes the service"] }]

/-- It does not execute the service for a token that is not valid. -/
abbrev dccfServesNoInvalidToken : Rule (SecurityStep "receives a service request of a consumer with an access token") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["DCCF"]
  applies x := x.inCase dccfServesNoInvalidTokenCases
  demands x := x.done = false
  respected := { roles := ["DCCF"], facts := [("the access token is valid", false)], deed := "executes the service", done := false }
  broken := { roles := ["DCCF"], facts := [("the access token is valid", false)], deed := "executes the service", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dccfServesNoInvalidToken.watch : Watch dccfServesNoInvalidToken where read := onOccasion "receives a service request of a consumer with an access token" dccfServesNoInvalidTokenCases

def dccfDeterminesTheProducersCases : List SecurityCase :=
  [{ who := ["DCCF"], no := ["the consumer named the producer"], deeds := ["determines the producers of the data as 23.288 6.2.6.3.2 says"] }]

/-- The DCCF determines the producers from which the data are to be collected, as 23.288 6.2.6.3.2 says. A consumer that named the producer itself leaves it nothing to determine. -/
abbrev dccfDeterminesTheProducers : Rule (SecurityStep "has accepted a request for data") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["DCCF"]
  applies x := x.inCase dccfDeterminesTheProducersCases
  demands x := x.done = true
  respected := { roles := ["DCCF"], facts := [("the consumer named the producer", false)], deed := "determines the producers of the data as 23.288 6.2.6.3.2 says", done := true }
  broken := { roles := ["DCCF"], facts := [("the consumer named the producer", false)], deed := "determines the producers of the data as 23.288 6.2.6.3.2 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dccfDeterminesTheProducers.watch : Watch dccfDeterminesTheProducers where read := onOccasion "has accepted a request for data" dccfDeterminesTheProducersCases

def dccfAsksATokenForTwoCases : List SecurityCase :=
  [{ who := ["DCCF"], deeds := ["sends the NRF a Nnrf_AccessToken_Get request", "includes the information that identifies the producer", "includes the information that identifies the consumer", "gives its own NF instance ID as nfInstanceId", "gives the NF instance ID of the consumer as sourceNfInstanceId", "includes the CCA that the consumer provided"] }]

/-- The DCCF asks the NRF with Nnrf_AccessToken_Get. The request tells the producer and the consumer, has the instance of the DCCF as `nfInstanceId` and that of the consumer as `sourceNfInstanceId`, and has the CCA that the consumer gave. -/
abbrev dccfAsksATokenForTwo : Rule (SecurityStep "needs an access token for a producer on behalf of a consumer") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["DCCF"]
  applies x := x.inCase dccfAsksATokenForTwoCases
  demands x := x.done = true
  respected := { roles := ["DCCF"], deed := "sends the NRF a Nnrf_AccessToken_Get request", done := true }
  broken := { roles := ["DCCF"], deed := "sends the NRF a Nnrf_AccessToken_Get request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dccfAsksATokenForTwo.watch : Watch dccfAsksATokenForTwo where read := onOccasion "needs an access token for a producer on behalf of a consumer" dccfAsksATokenForTwoCases

def nrfChecksBothCases : List SecurityCase :=
  [{ who := ["NRF"], no := ["the NRF is of Release 16 or earlier"], deeds := ["checks that the DCCF and the consumer may both access the service of the producers", "checks that the DCCF as proxy may request the service on behalf of the consumer", "authenticates both the DCCF and the consumer by a method of 13.3.1.2"] },
   { who := ["NRF"], so := ["the verification succeeds"], no := ["the NRF is of Release 16 or earlier"], deeds := ["generates the access token as 13.4.1.1.2 says", "provides the access token to the DCCF", "sets the subject of the token to the NF instance ID of the DCCF", "adds a claim with the identity of the consumer"] }]

/-- The NRF checks that the DCCF and the consumer may both use the service of the producers, and that the DCCF may ask for it as the proxy of the consumer. It authenticates both by one of the methods of 13.3.1.2. When this succeeds, it generates a token as 13.4.1.1.2 says and gives it to the DCCF: the subject is the instance of the DCCF, and an additional claim has the identity of the consumer. -/
abbrev nrfChecksBoth : Rule (SecurityStep "receives a request of the DCCF for an access token on behalf of a consumer") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfChecksBothCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the NRF is of Release 16 or earlier", false)], deed := "checks that the DCCF and the consumer may both access the service of the producers", done := true }
  broken := { roles := ["NRF"], facts := [("the NRF is of Release 16 or earlier", false)], deed := "checks that the DCCF and the consumer may both access the service of the producers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfChecksBoth.watch : Watch nrfChecksBoth where read := onOccasion "receives a request of the DCCF for an access token on behalf of a consumer" nrfChecksBothCases

def nrfGivesNoTokenUnverifiedCases : List SecurityCase :=
  [{ who := ["NRF"], no := ["the verification succeeds", "the NRF is of Release 16 or earlier"], deeds := ["generates the access token as 13.4.1.1.2 says", "provides the access token to the DCCF"] }]

/-- It gives no token when one of these checks fails. -/
abbrev nrfGivesNoTokenUnverified : Rule (SecurityStep "receives a request of the DCCF for an access token on behalf of a consumer") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfGivesNoTokenUnverifiedCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("the verification succeeds", false), ("the NRF is of Release 16 or earlier", false)], deed := "generates the access token as 13.4.1.1.2 says", done := false }
  broken := { roles := ["NRF"], facts := [("the verification succeeds", false), ("the NRF is of Release 16 or earlier", false)], deed := "generates the access token as 13.4.1.1.2 says", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfGivesNoTokenUnverified.watch : Watch nrfGivesNoTokenUnverified where read := onOccasion "receives a request of the DCCF for an access token on behalf of a consumer" nrfGivesNoTokenUnverifiedCases

def dccfAsksTheProducerCases : List SecurityCase :=
  [{ who := ["DCCF"], deeds := ["requests the service from the producer", "includes the CCA of the consumer in the request"] }]

/-- The DCCF asks the producer for the service, and its request has the CCA of the consumer. -/
abbrev dccfAsksTheProducer : Rule (SecurityStep "has the access token for a producer on behalf of a consumer") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["DCCF"]
  applies x := x.inCase dccfAsksTheProducerCases
  demands x := x.done = true
  respected := { roles := ["DCCF"], deed := "requests the service from the producer", done := true }
  broken := { roles := ["DCCF"], deed := "requests the service from the producer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dccfAsksTheProducer.watch : Watch dccfAsksTheProducer where read := onOccasion "has the access token for a producer on behalf of a consumer" dccfAsksTheProducerCases

def producerChecksBothCases : List SecurityCase :=
  [{ who := ["NF"], no := ["the producer is of Release 16 or earlier"], deeds := ["authenticates the consumer by its CCA"] },
   { who := ["NF"], so := ["the access token has a claim with the source NF instance ID"], no := ["the producer is of Release 16 or earlier"], deeds := ["checks the subject of the CCA against the source NF instance ID of the token"] },
   { who := ["NF"], no := ["the producer is of Release 16 or earlier", "the NRF is of Release 16 or earlier"], deeds := ["ensures that the token has an additional claim with the identity of the consumer"] },
   { who := ["NF"], deeds := ["authenticates and authorizes the DCCF as 13.3.2 and 13.4.1 say"] },
   { who := ["NF"], so := ["authentication and authorization succeed"], deeds := ["executes the service"] }]

/-- The producer authenticates the consumer by its CCA, and compares the subject of the CCA with the source instance that the token tells, when the token has this claim. It makes sure that the token has it, if the NRF is one that gives it. It authenticates and authorizes the DCCF as 13.3.2 and 13.4.1 say, and executes the service when all this succeeds. -/
abbrev producerChecksBoth : Rule (SecurityStep "receives a service request of the DCCF on behalf of a consumer") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerChecksBothCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the producer is of Release 16 or earlier", false)], deed := "authenticates the consumer by its CCA", done := true }
  broken := { roles := ["NF"], facts := [("the producer is of Release 16 or earlier", false)], deed := "authenticates the consumer by its CCA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerChecksBoth.watch : Watch producerChecksBoth where read := onOccasion "receives a service request of the DCCF on behalf of a consumer" producerChecksBothCases

def producerServesNobodyUncheckedCases : List SecurityCase :=
  [{ who := ["NF"], no := ["authentication and authorization succeed"], deeds := ["executes the service"] }]

/-- It does not execute the service when the authentication or the authorization fails. -/
abbrev producerServesNobodyUnchecked : Rule (SecurityStep "receives a service request of the DCCF on behalf of a consumer") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerServesNobodyUncheckedCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("authentication and authorization succeed", false)], deed := "executes the service", done := false }
  broken := { roles := ["NF"], facts := [("authentication and authorization succeed", false)], deed := "executes the service", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerServesNobodyUnchecked.watch : Watch producerServesNobodyUnchecked where read := onOccasion "receives a service request of the DCCF on behalf of a consumer" producerServesNobodyUncheckedCases

def producerGivesTheDataCases : List SecurityCase :=
  [{ who := ["NF"], no := ["the notifications are sent via the MFAF"], deeds := ["provides the requested data to the DCCF"] },
   { who := ["NF"], so := ["the notifications are sent via the MFAF"], deeds := ["provides the requested data to the MFAF"] }]

/-- The producer gives the data that were asked for to the DCCF, or to the MFAF where the notifications go by way of the MFAF. -/
abbrev producerGivesTheData : Rule (SecurityStep "has data for a consumer behind the DCCF") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerGivesTheDataCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the notifications are sent via the MFAF", false)], deed := "provides the requested data to the DCCF", done := true }
  broken := { roles := ["NF"], facts := [("the notifications are sent via the MFAF", false)], deed := "provides the requested data to the DCCF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerGivesTheData.watch : Watch producerGivesTheData where read := onOccasion "has data for a consumer behind the DCCF" producerGivesTheDataCases

def proxyForwardsTheDataCases : List SecurityCase :=
  [{ who := ["DCCF"], no := ["the notifications are sent via the MFAF"], deeds := ["forwards the data to the consumers"] },
   { who := ["MFAF"], so := ["the notifications are sent via the MFAF"], deeds := ["forwards the data to the consumers"] }]

/-- The DCCF, or the MFAF where it has this part, forwards the data that it received to the consumers. -/
abbrev proxyForwardsTheData : Rule (SecurityStep "receives the data that a consumer requested") where
  sources := [⟨"33.501", "X.2"⟩, ⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["DCCF", "MFAF"]
  applies x := x.inCase proxyForwardsTheDataCases
  demands x := x.done = true
  respected := { roles := ["DCCF"], facts := [("the notifications are sent via the MFAF", false)], deed := "forwards the data to the consumers", done := true }
  broken := { roles := ["DCCF"], facts := [("the notifications are sent via the MFAF", false)], deed := "forwards the data to the consumers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyForwardsTheData.watch : Watch proxyForwardsTheData where read := onOccasion "receives the data that a consumer requested" proxyForwardsTheDataCases

def dccfConfiguresTheMfafCases : List SecurityCase :=
  [{ who := ["DCCF"], deeds := ["asks the NRF for an access token for the services of the MFAF", "sends the MFAF the request Nmfaf_3daDataManagement_Configure", "includes the access token of the NRF in this request"] }]

/-- The DCCF asks the NRF for a token for the services of the MFAF, and then sends the MFAF the request Nmfaf_3daDataManagement_Configure with this token, as 23.288 6.2.6.3.2 says. -/
abbrev dccfConfiguresTheMfaf : Rule (SecurityStep "needs the MFAF to send the notifications") where
  sources := [⟨"33.501", "X.3"⟩]
  strength := .must
  actors := ["DCCF"]
  applies x := x.inCase dccfConfiguresTheMfafCases
  demands x := x.done = true
  respected := { roles := ["DCCF"], deed := "asks the NRF for an access token for the services of the MFAF", done := true }
  broken := { roles := ["DCCF"], deed := "asks the NRF for an access token for the services of the MFAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dccfConfiguresTheMfaf.watch : Watch dccfConfiguresTheMfaf where read := onOccasion "needs the MFAF to send the notifications" dccfConfiguresTheMfafCases

/-! ## Protection of the data (33.501 X.4, X.5, X.6) -/

def messagingFrameworkIsProtectedCases : List SecurityCase :=
  [{ who := ["MFAF", "NF"], deeds := ["protects the confidentiality of the transfer", "protects the integrity of the transfer", "protects the transfer against replay"] }]

/-- The data that go through the messaging framework have confidentiality, integrity and replay protection. -/
abbrev messagingFrameworkIsProtected : Rule (SecurityStep "transfers data between a source and a consumer via the messaging framework") where
  sources := [⟨"33.501", "X.4"⟩]
  strength := .must
  actors := ["MFAF", "NF"]
  applies x := x.inCase messagingFrameworkIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["MFAF"], deed := "protects the confidentiality of the transfer", done := true }
  broken := { roles := ["MFAF"], deed := "protects the confidentiality of the transfer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagingFrameworkIsProtected.watch : Watch messagingFrameworkIsProtected where read := onOccasion "transfers data between a source and a consumer via the messaging framework" messagingFrameworkIsProtectedCases

def mfafInterfacesSupportProtectionCases : List SecurityCase :=
  [{ who := ["MFAF", "NF"], deeds := ["supports confidentiality protection with the mechanism of clause 13", "supports integrity protection with the mechanism of clause 13", "supports replay protection with the mechanism of clause 13"] }]

/-- These protections are supported on the interfaces between the MFAF and the other entities, by the mechanism that clause 13 has for the service based architecture. -/
abbrev mfafInterfacesSupportProtection : Rule (SecurityStep "says what it supports on the interfaces with the MFAF") where
  sources := [⟨"33.501", "X.4"⟩]
  strength := .must
  actors := ["MFAF", "NF"]
  applies x := x.inCase mfafInterfacesSupportProtectionCases
  demands x := x.done = true
  respected := { roles := ["MFAF"], deed := "supports confidentiality protection with the mechanism of clause 13", done := true }
  broken := { roles := ["MFAF"], deed := "supports confidentiality protection with the mechanism of clause 13", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mfafInterfacesSupportProtection.watch : Watch mfafInterfacesSupportProtection where read := onOccasion "says what it supports on the interfaces with the MFAF" mfafInterfacesSupportProtectionCases

def nwdafReachesTheAfCases : List SecurityCase :=
  [{ who := ["NWDAF", "AF"], deeds := ["secures the communication between the NWDAF and the AF"] },
   { who := ["NWDAF"], so := ["the AF is in the domain of the operator"], deeds := ["communicates with the AF directly over a service based interface as clause 13 says"] },
   { who := ["NWDAF"], no := ["the AF is in the domain of the operator"], deeds := ["exchanges the messages with the AF through the NEF"] },
   { who := ["NEF"], no := ["the AF is in the domain of the operator"], deeds := ["applies the security of clause 12 to the exchange"] }]

/-- The communication between an NWDAF and an AF is secured. With an AF of the network of the operator, the NWDAF speaks directly, by the service based interface of clause 13. With an AF outside, the messages go through the NEF, with the security of clause 12. -/
abbrev nwdafReachesTheAf : Rule (SecurityStep "exchanges data for analytics with an AF") where
  sources := [⟨"33.501", "X.5"⟩]
  strength := .must
  actors := ["NWDAF", "AF", "NEF"]
  applies x := x.inCase nwdafReachesTheAfCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], deed := "secures the communication between the NWDAF and the AF", done := true }
  broken := { roles := ["NWDAF"], deed := "secures the communication between the NWDAF and the AF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwdafReachesTheAf.watch : Watch nwdafReachesTheAf where read := onOccasion "exchanges data for analytics with an AF" nwdafReachesTheAfCases

def outerAfIsNotReachedDirectlyCases : List SecurityCase :=
  [{ who := ["NWDAF"], no := ["the AF is in the domain of the operator"], deeds := ["communicates with the AF directly over a service based interface as clause 13 says"] }]

/-- The NWDAF does not speak directly with an AF outside the network of the operator. -/
abbrev outerAfIsNotReachedDirectly : Rule (SecurityStep "exchanges data for analytics with an AF") where
  sources := [⟨"33.501", "X.5"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase outerAfIsNotReachedDirectlyCases
  demands x := x.done = false
  respected := { roles := ["NWDAF"], facts := [("the AF is in the domain of the operator", false)], deed := "communicates with the AF directly over a service based interface as clause 13 says", done := false }
  broken := { roles := ["NWDAF"], facts := [("the AF is in the domain of the operator", false)], deed := "communicates with the AF directly over a service based interface as clause 13 says", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outerAfIsNotReachedDirectly.watch : Watch outerAfIsNotReachedDirectly where read := onOccasion "exchanges data for analytics with an AF" outerAfIsNotReachedDirectlyCases

def nwdafMayCollectFromTheAfCases : List SecurityCase :=
  [{ who := ["NWDAF"], deeds := ["collects data of UE applications from the AF"] },
   { who := ["NWDAF", "AF"], deeds := ["reuses the existing 5G security mechanism for the transfer of UE data"] }]

/-- An NWDAF may collect data of UE applications from an AF as input for its analytics, and the security that the 5G system has already can be used again for this transfer. -/
abbrev nwdafMayCollectFromTheAf : Rule (SecurityStep "exchanges data for analytics with an AF") where
  sources := [⟨"33.501", "X.5"⟩]
  strength := .may
  actors := ["NWDAF", "AF"]
  applies x := x.inCase nwdafMayCollectFromTheAfCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], deed := "collects data of UE applications from the AF", done := true }
  broken := { roles := ["NWDAF"], deed := "collects data of UE applications from the AF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwdafMayCollectFromTheAf.watch : Watch nwdafMayCollectFromTheAf where read := onOccasion "exchanges data for analytics with an AF" nwdafMayCollectFromTheAfCases

def functionsUseTlsCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["supports mutually authenticated TLS", "supports HTTPS"] },
   { who := ["NF"], so := ["both functions are in the same PLMN"], no := ["network security is provided by other means"], deeds := ["uses TLS for the transport"] },
   { who := ["NF"], so := ["both functions are in the same PLMN"], deeds := ["protects integrity, confidentiality and against replay"] }]

/-- Every function supports TLS with authentication of both sides, and HTTPS. In one network TLS protects the transport, unless the security of the network is provided in another way; in both cases the communication has integrity, confidentiality and replay protection. -/
abbrev functionsUseTls : Rule (SecurityStep "protects data and analytics in transit between functions") where
  sources := [⟨"33.501", "X.6"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase functionsUseTlsCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "supports mutually authenticated TLS", done := true }
  broken := { roles := ["NF"], deed := "supports mutually authenticated TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def functionsUseTls.watch : Watch functionsUseTls where read := onOccasion "protects data and analytics in transit between functions" functionsUseTlsCases

def analyticsNeedATokenCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["obtains an access token from the NRF"] }]

/-- A function gets an access token from the NRF to ask an analytics function for analytics, or to give it data. -/
abbrev analyticsNeedAToken : Rule (SecurityStep "requests analytics from an analytics function or provides data to it") where
  sources := [⟨"33.501", "X.6"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase analyticsNeedATokenCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "obtains an access token from the NRF", done := true }
  broken := { roles := ["NF"], deed := "obtains an access token from the NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def analyticsNeedAToken.watch : Watch analyticsNeedAToken where read := onOccasion "requests analytics from an analytics function or provides data to it" analyticsNeedATokenCases

def analyticsRespectConsentCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["complies with Annex V on user consent", "complies with 23.288 on user consent"] },
   { who := ["NWDAF"], so := ["the local regulations permit the NWDAF as enforcement point"], deeds := ["acts as the enforcement point of user consent", "meets the requirements of Annex V on the enforcement point"] }]

/-- The consent of the users is handled as Annex V and 23.288 say. Where the local regulations permit it, as for a visited and a home network under the same rules, the NWDAF is the enforcement point and meets what Annex V asks of one. -/
abbrev analyticsRespectConsent : Rule (SecurityStep "handles data of users for network automation") where
  sources := [⟨"33.501", "X.7"⟩]
  strength := .must
  actors := ["NF", "NWDAF"]
  applies x := x.inCase analyticsRespectConsentCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "complies with Annex V on user consent", done := true }
  broken := { roles := ["NF"], deed := "complies with Annex V on user consent", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def analyticsRespectConsent.watch : Watch analyticsRespectConsent where read := onOccasion "handles data of users for network automation" analyticsRespectConsentCases

/-! ## Analytics between two networks (33.501 X.8) -/

def entryNwdafControlsWhatLeavesCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it is the roaming entry NWDAF producer"], deeds := ["enforces the authorization at the level of data and analytics", "controls the amount of data and analytics exposed", "abstracts or hides internal aspects of the network in what it exposes"] }]

/-- The NWDAF producer that is the entry for roaming enforces the authorization at the level of data and analytics. It controls how much is exposed, and abstracts or hides what is internal to the network. -/
abbrev entryNwdafControlsWhatLeaves : Rule (SecurityStep "exposes data or analytics to a consumer of another PLMN") where
  sources := [⟨"33.501", "X.8.1"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase entryNwdafControlsWhatLeavesCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it is the roaming entry NWDAF producer", true)], deed := "enforces the authorization at the level of data and analytics", done := true }
  broken := { roles := ["NWDAF"], facts := [("it is the roaming entry NWDAF producer", true)], deed := "enforces the authorization at the level of data and analytics", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryNwdafControlsWhatLeaves.watch : Watch entryNwdafControlsWhatLeaves where read := onOccasion "exposes data or analytics to a consumer of another PLMN" entryNwdafControlsWhatLeavesCases

def entryNwdafMayHoldPoliciesCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it is the roaming entry NWDAF producer"], deeds := ["has the authorization policies of the operator configured locally"] }]

/-- The policies of the operator for this authorization can be configured in this NWDAF. -/
abbrev entryNwdafMayHoldPolicies : Rule (SecurityStep "exposes data or analytics to a consumer of another PLMN") where
  sources := [⟨"33.501", "X.8.1"⟩]
  strength := .may
  actors := ["NWDAF"]
  applies x := x.inCase entryNwdafMayHoldPoliciesCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it is the roaming entry NWDAF producer", true)], deed := "has the authorization policies of the operator configured locally", done := true }
  broken := { roles := ["NWDAF"], facts := [("it is the roaming entry NWDAF producer", true)], deed := "has the authorization policies of the operator configured locally", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryNwdafMayHoldPolicies.watch : Watch entryNwdafMayHoldPolicies where read := onOccasion "exposes data or analytics to a consumer of another PLMN" entryNwdafMayHoldPoliciesCases

def entryNwdafIsConfiguredCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["the policies are configured in the roaming entry NWDAF producer", "it is the roaming entry NWDAF producer"], deeds := ["is configured with a list of allowed analytics per PLMN"] },
   { who := ["NRF"], so := ["the policies are claims of the access token", "it is the NRF of the producer"], deeds := ["has the NF profile of the producer with the list of allowed Analytics IDs per PLMN"] }]

/-- With policies in the producer, the roaming entry NWDAF has beforehand a list of the analytics allowed for each PLMN. With policies in the token, the NRF of the producer has the NF profile of the producer, with the list of the Analytics IDs allowed for each PLMN. -/
abbrev entryNwdafIsConfigured : Rule (SecurityStep "is prepared for the exchange of analytics in roaming") where
  sources := [⟨"33.501", "X.8.2.1"⟩, ⟨"33.501", "X.8.2.2"⟩]
  strength := .must
  actors := ["NWDAF", "NRF"]
  applies x := x.inCase entryNwdafIsConfiguredCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("the policies are configured in the roaming entry NWDAF producer", true), ("it is the roaming entry NWDAF producer", true)], deed := "is configured with a list of allowed analytics per PLMN", done := true }
  broken := { roles := ["NWDAF"], facts := [("the policies are configured in the roaming entry NWDAF producer", true), ("it is the roaming entry NWDAF producer", true)], deed := "is configured with a list of allowed analytics per PLMN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryNwdafIsConfigured.watch : Watch entryNwdafIsConfigured where read := onOccasion "is prepared for the exchange of analytics in roaming" entryNwdafIsConfiguredCases

def roamingConsumerAsksCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["the policies are configured in the roaming entry NWDAF producer"], no := ["the policies are claims of the access token"], deeds := ["sends the roaming entry NWDAF a Nnwdaf_RoamingAnalytics subscription or request"] },
   { who := ["NWDAF"], so := ["the policies are configured in the roaming entry NWDAF producer", "token-based authorization is used"], deeds := ["has an access token of the PLMN of the producer before it sends the request"] },
   { who := ["NWDAF"], so := ["the policies are claims of the access token"], deeds := ["sends the NRF of its PLMN a Nnrf_AccessToken_Get request as 13.4.1 says"] },
   { who := ["NWDAF"], so := ["the policies are claims of the access token", "the requested analytics are within the claims of the token"], deeds := ["sends the roaming entry NWDAF a Nnwdaf_RoamingAnalytics subscription or request", "includes the issued token in the request"] }]

/-- The NWDAF consumer asks the roaming entry NWDAF with Nnwdaf_RoamingAnalytics. If tokens are used, it first has an access token of the network of the producer. With policies in the token, it asks the NRF of its own network for it, as 13.4.1 says, and sends the token with its request when the analytics are within the claims. -/
abbrev roamingConsumerAsks : Rule (SecurityStep "wants analytics of the roaming entry NWDAF of another PLMN") where
  sources := [⟨"33.501", "X.8.2.1"⟩, ⟨"33.501", "X.8.2.2"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase roamingConsumerAsksCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("the policies are configured in the roaming entry NWDAF producer", true), ("the policies are claims of the access token", false)], deed := "sends the roaming entry NWDAF a Nnwdaf_RoamingAnalytics subscription or request", done := true }
  broken := { roles := ["NWDAF"], facts := [("the policies are configured in the roaming entry NWDAF producer", true), ("the policies are claims of the access token", false)], deed := "sends the roaming entry NWDAF a Nnwdaf_RoamingAnalytics subscription or request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roamingConsumerAsks.watch : Watch roamingConsumerAsks where read := onOccasion "wants analytics of the roaming entry NWDAF of another PLMN" roamingConsumerAsksCases

def roamingConsumerStaysInItsClaimsCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["the policies are claims of the access token"], no := ["the requested analytics are within the claims of the token"], deeds := ["sends the roaming entry NWDAF a Nnwdaf_RoamingAnalytics subscription or request"] }]

/-- It does not ask for analytics that are outside the claims of its token. -/
abbrev roamingConsumerStaysInItsClaims : Rule (SecurityStep "wants analytics of the roaming entry NWDAF of another PLMN") where
  sources := [⟨"33.501", "X.8.2.2"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase roamingConsumerStaysInItsClaimsCases
  demands x := x.done = false
  respected := { roles := ["NWDAF"], facts := [("the policies are claims of the access token", true), ("the requested analytics are within the claims of the token", false)], deed := "sends the roaming entry NWDAF a Nnwdaf_RoamingAnalytics subscription or request", done := false }
  broken := { roles := ["NWDAF"], facts := [("the policies are claims of the access token", true), ("the requested analytics are within the claims of the token", false)], deed := "sends the roaming entry NWDAF a Nnwdaf_RoamingAnalytics subscription or request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roamingConsumerStaysInItsClaims.watch : Watch roamingConsumerStaysInItsClaims where read := onOccasion "wants analytics of the roaming entry NWDAF of another PLMN" roamingConsumerStaysInItsClaimsCases

def roamingRequestMayNameTheAnalyticsCases : List SecurityCase :=
  [{ who := ["NWDAF"], deeds := ["includes the Analytics ID in the access token request"] }]

/-- The request for a token to the NRF of the other network may have the Analytics ID. -/
abbrev roamingRequestMayNameTheAnalytics : Rule (SecurityStep "wants analytics of the roaming entry NWDAF of another PLMN") where
  sources := [⟨"33.501", "X.8.1"⟩, ⟨"33.501", "X.8.2.2"⟩]
  strength := .may
  actors := ["NWDAF"]
  applies x := x.inCase roamingRequestMayNameTheAnalyticsCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], deed := "includes the Analytics ID in the access token request", done := true }
  broken := { roles := ["NWDAF"], deed := "includes the Analytics ID in the access token request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roamingRequestMayNameTheAnalytics.watch : Watch roamingRequestMayNameTheAnalytics where read := onOccasion "wants analytics of the roaming entry NWDAF of another PLMN" roamingRequestMayNameTheAnalyticsCases

def nrfsOfBothNetworksActCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["it is the NRF of the consumer", "it received the request of the consumer"], deeds := ["forwards the request to the NRF of the producer as 13.4.1 says"] },
   { who := ["NRF"], so := ["it is the NRF of the consumer", "it received the response of the other NRF"], deeds := ["forwards the response to the consumer as 13.4.1 says"] },
   { who := ["NRF"], so := ["it is the NRF of the producer"], deeds := ["verifies the request as 13.4.1 says", "determines whether the visited PLMN may obtain the requested analytics from its allowed Analytics IDs"] },
   { who := ["NRF"], so := ["it is the NRF of the producer", "the verification succeeds"], deeds := ["issues the access token as 13.4.1 says"] }]

/-- The NRF of the consumer forwards the request to the NRF of the producer, and the response to the consumer. The NRF of the producer verifies the request as 13.4.1 says, and determines from the Analytics IDs allowed for the visited network whether it can have the analytics. If the verification succeeds, it issues the token. -/
abbrev nrfsOfBothNetworksAct : Rule (SecurityStep "receives an access token request or response for analytics in roaming") where
  sources := [⟨"33.501", "X.8.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfsOfBothNetworksActCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("it is the NRF of the consumer", true), ("it received the request of the consumer", true)], deed := "forwards the request to the NRF of the producer as 13.4.1 says", done := true }
  broken := { roles := ["NRF"], facts := [("it is the NRF of the consumer", true), ("it received the request of the consumer", true)], deed := "forwards the request to the NRF of the producer as 13.4.1 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfsOfBothNetworksAct.watch : Watch nrfsOfBothNetworksAct where read := onOccasion "receives an access token request or response for analytics in roaming" nrfsOfBothNetworksActCases

def nrfIssuesNoTokenForOtherAnalyticsCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["it is the NRF of the producer"], no := ["the verification succeeds"], deeds := ["issues the access token as 13.4.1 says"] }]

/-- If the verification fails, or if the visited network may not have these analytics, it issues no token. -/
abbrev nrfIssuesNoTokenForOtherAnalytics : Rule (SecurityStep "receives an access token request or response for analytics in roaming") where
  sources := [⟨"33.501", "X.8.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfIssuesNoTokenForOtherAnalyticsCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("it is the NRF of the producer", true), ("the verification succeeds", false)], deed := "issues the access token as 13.4.1 says", done := false }
  broken := { roles := ["NRF"], facts := [("it is the NRF of the producer", true), ("the verification succeeds", false)], deed := "issues the access token as 13.4.1 says", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfIssuesNoTokenForOtherAnalytics.watch : Watch nrfIssuesNoTokenForOtherAnalytics where read := onOccasion "receives an access token request or response for analytics in roaming" nrfIssuesNoTokenForOtherAnalyticsCases

def roamingTokenMayNameTheAnalyticsCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["it is the NRF of the producer", "the verification succeeds"], deeds := ["includes the allowed Analytics IDs of the visited PLMN in the token"] }]

/-- The claims of the token may have the Analytics ID, those allowed for the visited network. -/
abbrev roamingTokenMayNameTheAnalytics : Rule (SecurityStep "receives an access token request or response for analytics in roaming") where
  sources := [⟨"33.501", "X.8.1"⟩, ⟨"33.501", "X.8.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.inCase roamingTokenMayNameTheAnalyticsCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("it is the NRF of the producer", true), ("the verification succeeds", true)], deed := "includes the allowed Analytics IDs of the visited PLMN in the token", done := true }
  broken := { roles := ["NRF"], facts := [("it is the NRF of the producer", true), ("the verification succeeds", true)], deed := "includes the allowed Analytics IDs of the visited PLMN in the token", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roamingTokenMayNameTheAnalytics.watch : Watch roamingTokenMayNameTheAnalytics where read := onOccasion "receives an access token request or response for analytics in roaming" roamingTokenMayNameTheAnalyticsCases

def entryNwdafVerifiesAndProcessesCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["the policies are configured in the roaming entry NWDAF producer"], deeds := ["verifies the service request", "verifies the visited PLMN ID", "determines by its configured policies whether the requested analytics may be exposed to the consumer"] },
   { who := ["NWDAF"], so := ["the policies are configured in the roaming entry NWDAF producer", "token-based authorization is used"], deeds := ["verifies the access token"] },
   { who := ["NWDAF"], so := ["the policies are claims of the access token"], deeds := ["verifies the service request", "verifies the access token as 13.4.1 says", "verifies that the requested analytics are within the allowed Analytics IDs of the token"] },
   { who := ["NWDAF"], so := ["the verification succeeds", "the requested analytics are allowed for the PLMN of the consumer"], deeds := ["applies the security policies of the PLMN of the consumer to the requested analytics", "decides on anonymization, restriction or desensitization by the policy of the operator", "returns the requested and processed analytics"] }]

/-- The roaming entry NWDAF verifies the request and its token. With policies of its own it also verifies the PLMN ID of the visited network, and determines by them whether these analytics may go there; with policies in the token it looks whether they are among the Analytics IDs of the token. It applies the security policies of the operator for this network, decides on what to anonymize, to restrict or to desensitize, and returns the analytics that were asked for and so processed. -/
abbrev entryNwdafVerifiesAndProcesses : Rule (SecurityStep "receives a request for analytics from an NWDAF of another PLMN") where
  sources := [⟨"33.501", "X.8.2.1"⟩, ⟨"33.501", "X.8.2.2"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase entryNwdafVerifiesAndProcessesCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("the policies are configured in the roaming entry NWDAF producer", true)], deed := "verifies the service request", done := true }
  broken := { roles := ["NWDAF"], facts := [("the policies are configured in the roaming entry NWDAF producer", true)], deed := "verifies the service request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryNwdafVerifiesAndProcesses.watch : Watch entryNwdafVerifiesAndProcesses where read := onOccasion "receives a request for analytics from an NWDAF of another PLMN" entryNwdafVerifiesAndProcessesCases

def entryNwdafRefusesOtherAnalyticsCases : List SecurityCase :=
  [{ who := ["NWDAF"], no := ["the verification succeeds"], deeds := ["returns the requested and processed analytics"] },
   { who := ["NWDAF"], no := ["the requested analytics are allowed for the PLMN of the consumer"], deeds := ["returns the requested and processed analytics"] }]

/-- It returns no analytics when the verification fails, nor analytics that are not allowed for this network. -/
abbrev entryNwdafRefusesOtherAnalytics : Rule (SecurityStep "receives a request for analytics from an NWDAF of another PLMN") where
  sources := [⟨"33.501", "X.8.2.1"⟩, ⟨"33.501", "X.8.2.2"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase entryNwdafRefusesOtherAnalyticsCases
  demands x := x.done = false
  respected := { roles := ["NWDAF"], facts := [("the verification succeeds", false)], deed := "returns the requested and processed analytics", done := false }
  broken := { roles := ["NWDAF"], facts := [("the verification succeeds", false)], deed := "returns the requested and processed analytics", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryNwdafRefusesOtherAnalytics.watch : Watch entryNwdafRefusesOtherAnalytics where read := onOccasion "receives a request for analytics from an NWDAF of another PLMN" entryNwdafRefusesOtherAnalyticsCases

end FiveG.Security
