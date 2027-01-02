import FiveG.Security.Events

/-! The NEF and the AFs (33.501 12), what an AF learns of the use of a slice (16.6), the management of slices by someone outside (15), the monitoring of signalling (17), and the media related information (MRI) that an application server sends the UPF (18).
"STM" is Signalling Traffic Monitoring. The notes let the operator do without protection on an interface that it trusts, and advise on the data given to the UE ID service of the NEF: notes ask for nothing. "AS" is the application server and "AS proxy" its HTTP/3 proxy; clause 18 gives the work of the packet transform now to one and now to the other, so both names are accepted for it. The last part of 18.3, in a note, says how the keys of QUIC protect the MRI in a UDP option. -/
namespace FiveG.Security

/-! ## TLS and DTLS on these interfaces (33.501 12.2, 12.3, 15.2, 15.3, 17.2, 17.3) -/

def nfsAreExposedByTheNefCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["exposes them via the NEF"] }]

/-- Network functions expose themselves to the AFs of third parties through the NEF. -/
abbrev nfsAreExposedByTheNef : Rule (SecurityStep "exposes its capabilities or events to an AF of a third party") where
  sources := [⟨"33.501", "12.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase nfsAreExposedByTheNefCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "exposes them via the NEF", done := true }
  broken := { roles := ["NF"], deed := "exposes them via the NEF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfsAreExposedByTheNef.watch : Watch nfsAreExposedByTheNef where read := onOccasion "exposes its capabilities or events to an AF of a third party" nfsAreExposedByTheNefCases

def onlyKnownAfsProvideInformationCases : List SecurityCase :=
  [{ who := ["NEF"], no := ["the AF is authenticated"], deeds := ["lets the AF provide the information"] },
   { who := ["NEF"], no := ["the AF is authorized"], deeds := ["lets the AF provide the information"] }]

/-- An AF that is not authenticated, or not authorized, provides no information to the network. -/
abbrev onlyKnownAfsProvideInformation : Rule (SecurityStep "receives information that an AF provides to the 3GPP network") where
  sources := [⟨"33.501", "12.1"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase onlyKnownAfsProvideInformationCases
  demands x := x.done = false
  respected := { roles := ["NEF"], facts := [("the AF is authenticated", false)], deed := "lets the AF provide the information", done := false }
  broken := { roles := ["NEF"], facts := [("the AF is authenticated", false)], deed := "lets the AF provide the information", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyKnownAfsProvideInformation.watch : Watch onlyKnownAfsProvideInformation where read := onOccasion "receives information that an AF provides to the 3GPP network" onlyKnownAfsProvideInformationCases

def exposedInterfacesSupportTlsCases : List SecurityCase :=
  [{ who := ["NEF", "AF", "STM Management Producer", "STM Management Consumer"], deeds := ["supports TLS"] },
   { who := ["STM Data Producer", "STM Data Consumer"], so := ["TCP transports the monitoring data"], deeds := ["supports TLS"] },
   { who := ["STM Data Producer", "STM Data Consumer"], so := ["UDP transports the monitoring data"], deeds := ["supports DTLS"] }]

/-- TLS is supported between a NEF and an AF, for the management of monitoring, and for monitoring data over TCP; DTLS is for monitoring data over UDP. -/
abbrev exposedInterfacesSupportTls : Rule (SecurityStep "declares what it supports on an interface of exposure or monitoring") where
  sources := [⟨"33.501", "12.3"⟩, ⟨"33.501", "17.2"⟩, ⟨"33.501", "17.3"⟩]
  strength := .must
  actors := ["NEF", "AF", "STM Management Producer", "STM Management Consumer", "STM Data Producer", "STM Data Consumer"]
  applies x := x.inCase exposedInterfacesSupportTlsCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "supports TLS", done := true }
  broken := { roles := ["NEF"], deed := "supports TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exposedInterfacesSupportTls.watch : Watch exposedInterfacesSupportTls where read := onOccasion "declares what it supports on an interface of exposure or monitoring" exposedInterfacesSupportTlsCases

def exposedInterfacesUseTlsCases : List SecurityCase :=
  [{ who := ["NEF", "AF", "STM Management Producer", "STM Management Consumer"], deeds := ["authenticates both sides by TLS", "protects integrity, confidentiality and against replay by TLS"] },
   { who := ["management service producer", "management service consumer"], so := ["the consumer is outside the trust domain of the operator"], deeds := ["authenticates both sides by TLS", "protects integrity, confidentiality and against replay by TLS"] },
   { who := ["STM Data Producer", "STM Data Consumer"], so := ["TCP transports the monitoring data"], deeds := ["authenticates both sides by TLS", "protects integrity, confidentiality and against replay by TLS"] },
   { who := ["STM Data Producer", "STM Data Consumer"], so := ["UDP transports the monitoring data"], deeds := ["authenticates both sides by DTLS", "protects integrity, confidentiality and against replay by DTLS"] }]

/-- The same protocol gives mutual authentication, and protection of integrity, against replay and of confidentiality. For the management of slices, this is asked when the consumer is outside the trust domain of the operator. -/
abbrev exposedInterfacesUseTls : Rule (SecurityStep "communicates over an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "12.2"⟩, ⟨"33.501", "12.3"⟩, ⟨"33.501", "15.2"⟩, ⟨"33.501", "15.3"⟩, ⟨"33.501", "17.2"⟩, ⟨"33.501", "17.3"⟩]
  strength := .must
  actors := ["NEF", "AF", "STM Management Producer", "STM Management Consumer", "management service producer", "management service consumer", "STM Data Producer", "STM Data Consumer"]
  applies x := x.inCase exposedInterfacesUseTlsCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "authenticates both sides by TLS", done := true }
  broken := { roles := ["NEF"], deed := "authenticates both sides by TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exposedInterfacesUseTls.watch : Watch exposedInterfacesUseTls where read := onOccasion "communicates over an interface of exposure, management or monitoring" exposedInterfacesUseTlsCases

def monitoringDataIsProtectedAtTransportCases : List SecurityCase :=
  [{ who := ["STM Data Producer", "STM Data Consumer"], deeds := ["implements the protection at the transport layer"] }]

/-- For monitoring data, this protection belongs to the transport layer. -/
abbrev monitoringDataIsProtectedAtTransport : Rule (SecurityStep "communicates over an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "17.3"⟩]
  strength := .must
  actors := ["STM Data Producer", "STM Data Consumer"]
  applies x := x.inCase monitoringDataIsProtectedAtTransportCases
  demands x := x.done = true
  respected := { roles := ["STM Data Producer"], deed := "implements the protection at the transport layer", done := true }
  broken := { roles := ["STM Data Producer"], deed := "implements the protection at the transport layer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringDataIsProtectedAtTransport.watch : Watch monitoringDataIsProtectedAtTransport where read := onOccasion "communicates over an interface of exposure, management or monitoring" monitoringDataIsProtectedAtTransportCases

def exposedInterfacesFollowTheProfilesCases : List SecurityCase :=
  [{ who := ["NEF", "AF", "STM Management Producer", "STM Management Consumer", "STM Data Producer", "STM Data Consumer"], deeds := ["follows the TLS profile of 33.210 6.2"] },
   { who := ["management service producer", "management service consumer"], so := ["the consumer is outside the trust domain of the operator"], deeds := ["follows the TLS profile of 33.210 6.2"] }]

/-- TLS and DTLS follow the profile of 33.210 6.2. -/
abbrev exposedInterfacesFollowTheProfiles : Rule (SecurityStep "communicates over an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "12.3"⟩, ⟨"33.501", "15.2"⟩, ⟨"33.501", "15.3"⟩, ⟨"33.501", "17.2"⟩, ⟨"33.501", "17.3"⟩]
  strength := .must
  actors := ["NEF", "AF", "STM Management Producer", "STM Management Consumer", "STM Data Producer", "STM Data Consumer", "management service producer", "management service consumer"]
  applies x := x.inCase exposedInterfacesFollowTheProfilesCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "follows the TLS profile of 33.210 6.2", done := true }
  broken := { roles := ["NEF"], deed := "follows the TLS profile of 33.210 6.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exposedInterfacesFollowTheProfiles.watch : Watch exposedInterfacesFollowTheProfiles where read := onOccasion "communicates over an interface of exposure, management or monitoring" exposedInterfacesFollowTheProfilesCases

def certificatesAuthenticateTheAfCases : List SecurityCase :=
  [{ who := ["NEF", "AF"], so := ["the AF is outside the 3GPP operator domain"], deeds := ["authenticates with client and server certificates"] }]

/-- With an AF outside the domain of the operator, certificates of both sides serve for the authentication. -/
abbrev certificatesAuthenticateTheAf : Rule (SecurityStep "communicates over an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "12.2"⟩]
  strength := .must
  actors := ["NEF", "AF"]
  applies x := x.inCase certificatesAuthenticateTheAfCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the AF is outside the 3GPP operator domain", true)], deed := "authenticates with client and server certificates", done := true }
  broken := { roles := ["NEF"], facts := [("the AF is outside the 3GPP operator domain", true)], deed := "authenticates with client and server certificates", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def certificatesAuthenticateTheAf.watch : Watch certificatesAuthenticateTheAf where read := onOccasion "communicates over an interface of exposure, management or monitoring" certificatesAuthenticateTheAfCases

def exposedCertificatesFollowTheProfileCases : List SecurityCase :=
  [{ who := ["NEF", "AF", "management service producer", "management service consumer", "STM Management Producer", "STM Management Consumer", "STM Data Producer", "STM Data Consumer"], deeds := ["follows the certificate profile of 33.310 6.1.3a", "uses the identities in the end entity certificates for authentication and policy checks"] }]

/-- Certificates follow the profile of 33.310 6.1.3a, and the identities in the end entity certificates serve for the authentication and for the checks of policy. -/
abbrev exposedCertificatesFollowTheProfile : Rule (SecurityStep "uses certificates on an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "12.2"⟩, ⟨"33.501", "15.2"⟩, ⟨"33.501", "15.3"⟩, ⟨"33.501", "17.2"⟩, ⟨"33.501", "17.3"⟩]
  strength := .must
  actors := ["NEF", "AF", "management service producer", "management service consumer", "STM Management Producer", "STM Management Consumer", "STM Data Producer", "STM Data Consumer"]
  applies x := x.inCase exposedCertificatesFollowTheProfileCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "follows the certificate profile of 33.310 6.1.3a", done := true }
  broken := { roles := ["NEF"], deed := "follows the certificate profile of 33.310 6.1.3a", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exposedCertificatesFollowTheProfile.watch : Watch exposedCertificatesFollowTheProfile where read := onOccasion "uses certificates on an interface of exposure, management or monitoring" exposedCertificatesFollowTheProfileCases

def managementHasTwoKindsOfCredentialsCases : List SecurityCase :=
  [{ who := ["management service producer", "management service consumer"], so := ["the consumer is outside the trust domain of the operator"], deeds := ["authenticates with client and server certificates or with pre-shared keys"] }]

/-- For the management of slices from outside, the credentials of TLS are certificates or pre-shared keys. -/
abbrev managementHasTwoKindsOfCredentials : Rule (SecurityStep "communicates over an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "15.2"⟩]
  strength := .must
  actors := ["management service producer", "management service consumer"]
  applies x := x.inCase managementHasTwoKindsOfCredentialsCases
  demands x := x.done = true
  respected := { roles := ["management service producer"], facts := [("the consumer is outside the trust domain of the operator", true)], deed := "authenticates with client and server certificates or with pre-shared keys", done := true }
  broken := { roles := ["management service producer"], facts := [("the consumer is outside the trust domain of the operator", true)], deed := "authenticates with client and server certificates or with pre-shared keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managementHasTwoKindsOfCredentials.watch : Watch managementHasTwoKindsOfCredentials where read := onOccasion "communicates over an interface of exposure, management or monitoring" managementHasTwoKindsOfCredentialsCases

def sharedKeysFollowTheirRfcCases : List SecurityCase :=
  [{ who := ["management service producer", "management service consumer"], so := ["the version is TLS 1.2"], deeds := ["follows RFC 5489"] },
   { who := ["management service producer", "management service consumer"], so := ["the version is TLS 1.3"], deeds := ["follows RFC 8446"] }]

/-- Pre-shared keys are used as RFC 5489 says with TLS 1.2, and as RFC 8446 says with TLS 1.3. -/
abbrev sharedKeysFollowTheirRfc : Rule (SecurityStep "uses pre-shared keys on the management interface") where
  sources := [⟨"33.501", "15.2"⟩]
  strength := .must
  actors := ["management service producer", "management service consumer"]
  applies x := x.inCase sharedKeysFollowTheirRfcCases
  demands x := x.done = true
  respected := { roles := ["management service producer"], facts := [("the version is TLS 1.2", true)], deed := "follows RFC 5489", done := true }
  broken := { roles := ["management service producer"], facts := [("the version is TLS 1.2", true)], deed := "follows RFC 5489", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedKeysFollowTheirRfc.watch : Watch sharedKeysFollowTheirRfc where read := onOccasion "uses pre-shared keys on the management interface" sharedKeysFollowTheirRfcCases

/-! ## Authorization of what is asked (33.501 12.4, 12.5, 15.4) -/

def nefAuthorizesTheAfCases : List SecurityCase :=
  [{ who := ["NEF"], deeds := ["determines whether the AF is authorized to send requests for the network entity", "authorizes the requests with the OAuth-based mechanism of RFC 6749"] }]

/-- The NEF determines whether the AF may send such requests, and authorizes them by OAuth as RFC 6749 says. -/
abbrev nefAuthorizesTheAf : Rule (SecurityStep "receives a request of an authenticated AF for a 3GPP network entity") where
  sources := [⟨"33.501", "12.4"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefAuthorizesTheAfCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "determines whether the AF is authorized to send requests for the network entity", done := true }
  broken := { roles := ["NEF"], deed := "determines whether the AF is authorized to send requests for the network entity", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefAuthorizesTheAf.watch : Watch nefAuthorizesTheAf where read := onOccasion "receives a request of an authenticated AF for a 3GPP network entity" nefAuthorizesTheAfCases

def capifChoosesTheMethodCases : List SecurityCase :=
  [{ who := ["CAPIF core function"], deeds := ["chooses the CAPIF-2e security method of 33.122 6.5.2 for the NEF-AF interface"] }]

/-- With CAPIF, its core function chooses the security method of CAPIF-2e, among those of 33.122 6.5.2, for the authentication and the protection between the NEF and the AF. -/
abbrev capifChoosesTheMethod : Rule (SecurityStep "serves a NEF that supports CAPIF for external exposure") where
  sources := [⟨"33.501", "12.5"⟩]
  strength := .must
  actors := ["CAPIF core function"]
  applies x := x.inCase capifChoosesTheMethodCases
  demands x := x.done = true
  respected := { roles := ["CAPIF core function"], deed := "chooses the CAPIF-2e security method of 33.122 6.5.2 for the NEF-AF interface", done := true }
  broken := { roles := ["CAPIF core function"], deed := "chooses the CAPIF-2e security method of 33.122 6.5.2 for the NEF-AF interface", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capifChoosesTheMethod.watch : Watch capifChoosesTheMethod where read := onOccasion "serves a NEF that supports CAPIF for external exposure" capifChoosesTheMethodCases

def producerAuthorizesTheConsumerCases : List SecurityCase :=
  [{ who := ["management service producer"], deeds := ["determines whether the consumer is authorized to send requests", "authorizes the requests by OAuth of RFC 6749 or by its local policy"] }]

/-- The producer determines whether the consumer may send requests, and authorizes them in one of two ways: by OAuth as RFC 6749 says, or by its local policy. -/
abbrev producerAuthorizesTheConsumer : Rule (SecurityStep "receives a request of an authenticated management service consumer") where
  sources := [⟨"33.501", "15.4"⟩]
  strength := .must
  actors := ["management service producer"]
  applies x := x.inCase producerAuthorizesTheConsumerCases
  demands x := x.done = true
  respected := { roles := ["management service producer"], deed := "determines whether the consumer is authorized to send requests", done := true }
  broken := { roles := ["management service producer"], deed := "determines whether the consumer is authorized to send requests", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerAuthorizesTheConsumer.watch : Watch producerAuthorizesTheConsumer where read := onOccasion "receives a request of an authenticated management service consumer" producerAuthorizesTheConsumerCases

/-! ## An AF and the use of a slice (33.501 16.6) -/

def insideAfMayGetTheSliceCases : List SecurityCase :=
  [{ who := ["NEF", "NSACF"], so := ["the AF is in the 3GPP operator domain"], deeds := ["sends the S-NSSAI to the AF"] }]

/-- An AF in the domain of the operator may be sent the S-NSSAI. -/
abbrev insideAfMayGetTheSlice : Rule (SecurityStep "sends an AF information on the use of a slice") where
  sources := [⟨"33.501", "16.6.2"⟩]
  strength := .may
  actors := ["NEF", "NSACF"]
  applies x := x.inCase insideAfMayGetTheSliceCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the AF is in the 3GPP operator domain", true)], deed := "sends the S-NSSAI to the AF", done := true }
  broken := { roles := ["NEF"], facts := [("the AF is in the 3GPP operator domain", true)], deed := "sends the S-NSSAI to the AF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def insideAfMayGetTheSlice.watch : Watch insideAfMayGetTheSlice where read := onOccasion "sends an AF information on the use of a slice" insideAfMayGetTheSliceCases

def outsideAfGetsNoSliceCases : List SecurityCase :=
  [{ who := ["NEF", "NSACF"], no := ["the AF is in the 3GPP operator domain"], deeds := ["sends the S-NSSAI to the AF"] }]

/-- An AF outside it may not. -/
abbrev outsideAfGetsNoSlice : Rule (SecurityStep "sends an AF information on the use of a slice") where
  sources := [⟨"33.501", "16.6.2"⟩]
  strength := .must
  actors := ["NEF", "NSACF"]
  applies x := x.inCase outsideAfGetsNoSliceCases
  demands x := x.done = false
  respected := { roles := ["NEF"], facts := [("the AF is in the 3GPP operator domain", false)], deed := "sends the S-NSSAI to the AF", done := false }
  broken := { roles := ["NEF"], facts := [("the AF is in the 3GPP operator domain", false)], deed := "sends the S-NSSAI to the AF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outsideAfGetsNoSlice.watch : Watch outsideAfGetsNoSlice where read := onOccasion "sends an AF information on the use of a slice" outsideAfGetsNoSliceCases

def quotaAfIsAuthenticatedCases : List SecurityCase :=
  [{ who := ["NEF"], deeds := ["has the AF authenticated by clause 12 or 13", "has the AF authorized by clause 12 or 13 or by the local configuration"] }]

/-- The AF is authenticated as clause 12 or 13 says, and authorized as they say or by the local configuration of the NEF. -/
abbrev quotaAfIsAuthenticated : Rule (SecurityStep "lets an AF subscribe or unsubscribe to the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase quotaAfIsAuthenticatedCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "has the AF authenticated by clause 12 or 13", done := true }
  broken := { roles := ["NEF"], deed := "has the AF authenticated by clause 12 or 13", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quotaAfIsAuthenticated.watch : Watch quotaAfIsAuthenticated where read := onOccasion "lets an AF subscribe or unsubscribe to the use of a slice" quotaAfIsAuthenticatedCases

def quotaAfGetsItsTokenCases : List SecurityCase :=
  [{ who := ["NRF", "NEF", "CAPIF core function"], so := ["a token based authorization mechanism is used"], deeds := ["generates a token for the AF"] }]

/-- Where tokens are the means of authorization, one is then generated for the AF. -/
abbrev quotaAfGetsItsToken : Rule (SecurityStep "has authenticated and authorized an AF for the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NRF", "NEF", "CAPIF core function"]
  applies x := x.inCase quotaAfGetsItsTokenCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("a token based authorization mechanism is used", true)], deed := "generates a token for the AF", done := true }
  broken := { roles := ["NRF"], facts := [("a token based authorization mechanism is used", true)], deed := "generates a token for the AF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quotaAfGetsItsToken.watch : Watch quotaAfGetsItsToken where read := onOccasion "has authenticated and authorized an AF for the use of a slice" quotaAfGetsItsTokenCases

def afSubscribesAtTheNefCases : List SecurityCase :=
  [{ who := ["AF"], deeds := ["sends Nnef_EventExposure_Subscribe or Unsubscribe to the NEF", "includes the Event ID, the Event Filter and the Event Reporting information"] }]

/-- The AF sends the NEF an event exposure request with the event ID, the event filter and the reporting information. -/
abbrev afSubscribesAtTheNef : Rule (SecurityStep "subscribes or unsubscribes to the number of UEs or PDU sessions of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["AF"]
  applies x := x.inCase afSubscribesAtTheNefCases
  demands x := x.done = true
  respected := { roles := ["AF"], deed := "sends Nnef_EventExposure_Subscribe or Unsubscribe to the NEF", done := true }
  broken := { roles := ["AF"], deed := "sends Nnef_EventExposure_Subscribe or Unsubscribe to the NEF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afSubscribesAtTheNef.watch : Watch afSubscribesAtTheNef where read := onOccasion "subscribes or unsubscribes to the number of UEs or PDU sessions of a slice" afSubscribesAtTheNefCases

def outsideAfNamesItsServiceCases : List SecurityCase :=
  [{ who := ["AF"], so := ["the AF is outside the 3GPP operator domain"], deeds := ["uses the AF-Service-Identifier as Event Filter"] }]

/-- The filter of an AF outside the domain is its AF-Service-Identifier. -/
abbrev outsideAfNamesItsService : Rule (SecurityStep "subscribes or unsubscribes to the number of UEs or PDU sessions of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["AF"]
  applies x := x.inCase outsideAfNamesItsServiceCases
  demands x := x.done = true
  respected := { roles := ["AF"], facts := [("the AF is outside the 3GPP operator domain", true)], deed := "uses the AF-Service-Identifier as Event Filter", done := true }
  broken := { roles := ["AF"], facts := [("the AF is outside the 3GPP operator domain", true)], deed := "uses the AF-Service-Identifier as Event Filter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outsideAfNamesItsService.watch : Watch outsideAfNamesItsService where read := onOccasion "subscribes or unsubscribes to the number of UEs or PDU sessions of a slice" outsideAfNamesItsServiceCases

def nefAnswersTheAfCases : List SecurityCase :=
  [{ who := ["NEF"], deeds := ["confirms with a Subscribe or Unsubscribe Response to the AF"] },
   { who := ["NEF"], so := ["the AF is outside the 3GPP operator domain"], deeds := ["uses the mapped AF-Service-Identifier as Event Filter in the response"] }]

/-- The NEF confirms to the AF. For one outside the domain, the filter in the answer is the mapped AF-Service-Identifier. -/
abbrev nefAnswersTheAf : Rule (SecurityStep "receives the subscription or unsubscription of an AF to the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefAnswersTheAfCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "confirms with a Subscribe or Unsubscribe Response to the AF", done := true }
  broken := { roles := ["NEF"], deed := "confirms with a Subscribe or Unsubscribe Response to the AF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefAnswersTheAf.watch : Watch nefAnswersTheAf where read := onOccasion "receives the subscription or unsubscription of an AF to the use of a slice" nefAnswersTheAfCases

def nefChecksTheAfTokenCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the AF has a token"], deeds := ["checks the authorization of the AF by its token", "checks that the token claims match the identity of the AF and the Event Filter"] }]

/-- With a token, the NEF checks by it that the AF may have this subscription: the claims match the identity of the AF and the filter. -/
abbrev nefChecksTheAfToken : Rule (SecurityStep "receives the subscription or unsubscription of an AF to the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefChecksTheAfTokenCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the AF has a token", true)], deed := "checks the authorization of the AF by its token", done := true }
  broken := { roles := ["NEF"], facts := [("the AF has a token", true)], deed := "checks the authorization of the AF by its token", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefChecksTheAfToken.watch : Watch nefChecksTheAfToken where read := onOccasion "receives the subscription or unsubscription of an AF to the use of a slice" nefChecksTheAfTokenCases

def nefMayLookForTheNsacfCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the AF is authorized"], deeds := ["queries the NRF for the NSACF responsible for the S-NSSAI"] }]

/-- For an AF that passes, the NEF may ask the NRF which NSACF has the S-NSSAI. -/
abbrev nefMayLookForTheNsacf : Rule (SecurityStep "has checked an AF for a subscription to the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .may
  actors := ["NEF"]
  applies x := x.inCase nefMayLookForTheNsacfCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the AF is authorized", true)], deed := "queries the NRF for the NSACF responsible for the S-NSSAI", done := true }
  broken := { roles := ["NEF"], facts := [("the AF is authorized", true)], deed := "queries the NRF for the NSACF responsible for the S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefMayLookForTheNsacf.watch : Watch nefMayLookForTheNsacf where read := onOccasion "has checked an AF for a subscription to the use of a slice" nefMayLookForTheNsacfCases

def unauthorizedAfGetsNoQueryCases : List SecurityCase :=
  [{ who := ["NEF"], no := ["the AF is authorized"], deeds := ["queries the NRF for the NSACF responsible for the S-NSSAI", "forwards the request to the NSACF"] }]

/-- For another it does not, nor does it forward the request. -/
abbrev unauthorizedAfGetsNoQuery : Rule (SecurityStep "has checked an AF for a subscription to the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase unauthorizedAfGetsNoQueryCases
  demands x := x.done = false
  respected := { roles := ["NEF"], facts := [("the AF is authorized", false)], deed := "queries the NRF for the NSACF responsible for the S-NSSAI", done := false }
  broken := { roles := ["NEF"], facts := [("the AF is authorized", false)], deed := "queries the NRF for the NSACF responsible for the S-NSSAI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedAfGetsNoQuery.watch : Watch unauthorizedAfGetsNoQuery where read := onOccasion "has checked an AF for a subscription to the use of a slice" unauthorizedAfGetsNoQueryCases

def nefForwardsToTheNsacfCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the AF is authorized"], deeds := ["forwards the request to the NSACF"] },
   { who := ["NEF"], so := ["the AF is authorized", "the AF is outside the 3GPP operator domain"], deeds := ["maps the AF-Service-Identifier to the S-NSSAI", "uses the mapped S-NSSAI as Event Filter towards the NSACF"] }]

/-- The NEF forwards the request to the NSACF. For an AF outside the domain, the filter is now the S-NSSAI to which the NEF maps the AF-Service-Identifier. -/
abbrev nefForwardsToTheNsacf : Rule (SecurityStep "has checked an AF for a subscription to the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefForwardsToTheNsacfCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the AF is authorized", true)], deed := "forwards the request to the NSACF", done := true }
  broken := { roles := ["NEF"], facts := [("the AF is authorized", true)], deed := "forwards the request to the NSACF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefForwardsToTheNsacf.watch : Watch nefForwardsToTheNsacf where read := onOccasion "has checked an AF for a subscription to the use of a slice" nefForwardsToTheNsacfCases

def nsacfConfirmsCases : List SecurityCase :=
  [{ who := ["NSACF"], deeds := ["confirms with a Subscribe or Unsubscribe Response to the NEF"] }]

/-- The NSACF confirms to the NEF. -/
abbrev nsacfConfirms : Rule (SecurityStep "receives a subscription or unsubscription from the NEF") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NSACF"]
  applies x := x.inCase nsacfConfirmsCases
  demands x := x.done = true
  respected := { roles := ["NSACF"], deed := "confirms with a Subscribe or Unsubscribe Response to the NEF", done := true }
  broken := { roles := ["NSACF"], deed := "confirms with a Subscribe or Unsubscribe Response to the NEF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsacfConfirms.watch : Watch nsacfConfirms where read := onOccasion "receives a subscription or unsubscription from the NEF" nsacfConfirmsCases

def nsacfNotifiesTheNefCases : List SecurityCase :=
  [{ who := ["NSACF"], deeds := ["sends Nnsacf_SliceEventExposure_Notify to the NEF with the Event ID, the Event Filter and the Event Reporting information"] }]

/-- The NSACF sends the notification to the NEF, with the event ID, the filter and the reporting information. -/
abbrev nsacfNotifiesTheNef : Rule (SecurityStep "has to notify an AF of the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NSACF"]
  applies x := x.inCase nsacfNotifiesTheNefCases
  demands x := x.done = true
  respected := { roles := ["NSACF"], deed := "sends Nnsacf_SliceEventExposure_Notify to the NEF with the Event ID, the Event Filter and the Event Reporting information", done := true }
  broken := { roles := ["NSACF"], deed := "sends Nnsacf_SliceEventExposure_Notify to the NEF with the Event ID, the Event Filter and the Event Reporting information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsacfNotifiesTheNef.watch : Watch nsacfNotifiesTheNef where read := onOccasion "has to notify an AF of the use of a slice" nsacfNotifiesTheNefCases

def nefNotifiesTheAfCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the reports come from a single NSACF"], deeds := ["forwards the message to the AF with Nnef_EventExposure_Notify"] },
   { who := ["NEF"], so := ["the reports come from several NSACFs"], deeds := ["aggregates the reporting information in Nnef_EventExposure_Notify to the AF"] },
   { who := ["NEF"], so := ["the AF is outside the 3GPP operator domain"], deeds := ["uses the AF-Service-Identifier mapped from the S-NSSAI as Event Filter"] }]

/-- The NEF passes the message of a single NSACF on, and aggregates the reports of several. For an AF outside the domain, the filter is the AF-Service-Identifier mapped from the S-NSSAI. -/
abbrev nefNotifiesTheAf : Rule (SecurityStep "receives a notification of an NSACF for an AF") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefNotifiesTheAfCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the reports come from a single NSACF", true)], deed := "forwards the message to the AF with Nnef_EventExposure_Notify", done := true }
  broken := { roles := ["NEF"], facts := [("the reports come from a single NSACF", true)], deed := "forwards the message to the AF with Nnef_EventExposure_Notify", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefNotifiesTheAf.watch : Watch nefNotifiesTheAf where read := onOccasion "receives a notification of an NSACF for an AF" nefNotifiesTheAfCases

/-! ## Media related information: the tunnel (33.501 18.1, 18.2.1, 18.2.2, 18.3) -/

def mriIsProtectedCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy", "UPF"], deeds := ["encrypts the MRI", "protects the integrity of the MRI"] }]

/-- Between the application server and the UPF, MRI is encrypted and has its integrity protected. -/
abbrev mriIsProtected : Rule (SecurityStep "transfers MRI between the AS and the UPF") where
  sources := [⟨"33.501", "18.1"⟩]
  strength := .must
  actors := ["AS", "AS proxy", "UPF"]
  applies x := x.inCase mriIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "encrypts the MRI", done := true }
  broken := { roles := ["AS"], deed := "encrypts the MRI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mriIsProtected.watch : Watch mriIsProtected where read := onOccasion "transfers MRI between the AS and the UPF" mriIsProtectedCases

def upfConnectsToTheProxyCases : List SecurityCase :=
  [{ who := ["UPF"], deeds := ["acts as HTTP/3 client", "establishes a QUIC connection with the AS proxy", "uses connect-UDP of RFC 9298"] }]

/-- The UPF, as HTTP/3 client, establishes a QUIC connection with the proxy, using connect-UDP of RFC 9298. -/
abbrev upfConnectsToTheProxy : Rule (SecurityStep "sets up the connection for MRI with connect-UDP") where
  sources := [⟨"33.501", "18.2.1"⟩, ⟨"33.501", "18.2.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.inCase upfConnectsToTheProxyCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "acts as HTTP/3 client", done := true }
  broken := { roles := ["UPF"], deed := "acts as HTTP/3 client", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfConnectsToTheProxy.watch : Watch upfConnectsToTheProxy where read := onOccasion "sets up the connection for MRI with connect-UDP" upfConnectsToTheProxyCases

def quicFollowsTheTlsProfileCases : List SecurityCase :=
  [{ who := ["UPF", "AS proxy"], deeds := ["follows the TLS 1.3 profile of 33.210 6.2.2"] }]

/-- The handshake of TLS 1.3 and its cipher suites follow 33.210 6.2.2. -/
abbrev quicFollowsTheTlsProfile : Rule (SecurityStep "sets up the connection for MRI with connect-UDP") where
  sources := [⟨"33.501", "18.2.2"⟩]
  strength := .must
  actors := ["UPF", "AS proxy"]
  applies x := x.inCase quicFollowsTheTlsProfileCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "follows the TLS 1.3 profile of 33.210 6.2.2", done := true }
  broken := { roles := ["UPF"], deed := "follows the TLS 1.3 profile of 33.210 6.2.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quicFollowsTheTlsProfile.watch : Watch quicFollowsTheTlsProfile where read := onOccasion "sets up the connection for MRI with connect-UDP" quicFollowsTheTlsProfileCases

def proxyAddressIsGivenCases : List SecurityCase :=
  [{ who := ["AF"], deeds := ["sends the UPF the necessary parameters such as the AS proxy connect address"] }]

/-- The AF sends the UPF what it needs for this, such as the connect address of the proxy, by way of the NEF, the PCF and the SMF. -/
abbrev proxyAddressIsGiven : Rule (SecurityStep "wants MRI sent to the UPF with connect-UDP") where
  sources := [⟨"33.501", "18.2.2"⟩]
  strength := .must
  actors := ["AF"]
  applies x := x.inCase proxyAddressIsGivenCases
  demands x := x.done = true
  respected := { roles := ["AF"], deed := "sends the UPF the necessary parameters such as the AS proxy connect address", done := true }
  broken := { roles := ["AF"], deed := "sends the UPF the necessary parameters such as the AS proxy connect address", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyAddressIsGiven.watch : Watch proxyAddressIsGiven where read := onOccasion "wants MRI sent to the UPF with connect-UDP" proxyAddressIsGivenCases

def proxyCertificateIsMatchedCases : List SecurityCase :=
  [{ who := ["UPF"], deeds := ["matches the host component of the URL against the identifier of the server certificate"] }]

/-- The UPF compares the host of the URL with the identifier in the certificate, as RFC 9114 and RFC 9525 say. -/
abbrev proxyCertificateIsMatched : Rule (SecurityStep "receives the server certificate of the AS proxy") where
  sources := [⟨"33.501", "18.2.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.inCase proxyCertificateIsMatchedCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "matches the host component of the URL against the identifier of the server certificate", done := true }
  broken := { roles := ["UPF"], deed := "matches the host component of the URL against the identifier of the server certificate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyCertificateIsMatched.watch : Watch proxyCertificateIsMatched where read := onOccasion "receives the server certificate of the AS proxy" proxyCertificateIsMatchedCases

def proxyCertificateFollowsTheProfileCases : List SecurityCase :=
  [{ who := ["UPF", "AS proxy"], deeds := ["follows the certificate profile of 33.310 6.1.3a"] }]

/-- The certificates are of the profile of 33.310 6.1.3a. -/
abbrev proxyCertificateFollowsTheProfile : Rule (SecurityStep "presents a certificate on the connection for MRI") where
  sources := [⟨"33.501", "18.2.2"⟩]
  strength := .must
  actors := ["UPF", "AS proxy"]
  applies x := x.inCase proxyCertificateFollowsTheProfileCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "follows the certificate profile of 33.310 6.1.3a", done := true }
  broken := { roles := ["UPF"], deed := "follows the certificate profile of 33.310 6.1.3a", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyCertificateFollowsTheProfile.watch : Watch proxyCertificateFollowsTheProfile where read := onOccasion "presents a certificate on the connection for MRI" proxyCertificateFollowsTheProfileCases

def tunnelCarriesTheMriCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy"], deeds := ["sends the MRI in HTTP datagrams that contain the end-to-end UDP payload and the MRI", "secures them by the QUIC connection with the UPF"] }]

/-- In Tunnelling mode, the payload for the UE and the MRI go together in HTTP datagrams, under the security of the QUIC connection. -/
abbrev tunnelCarriesTheMri : Rule (SecurityStep "sends MRI in Tunnelling mode") where
  sources := [⟨"33.501", "18.2.1"⟩]
  strength := .must
  actors := ["AS", "AS proxy"]
  applies x := x.inCase tunnelCarriesTheMriCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "sends the MRI in HTTP datagrams that contain the end-to-end UDP payload and the MRI", done := true }
  broken := { roles := ["AS"], deed := "sends the MRI in HTTP datagrams that contain the end-to-end UDP payload and the MRI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelCarriesTheMri.watch : Watch tunnelCarriesTheMri where read := onOccasion "sends MRI in Tunnelling mode" tunnelCarriesTheMriCases

def upfTakesTheMriOutCases : List SecurityCase :=
  [{ who := ["UPF"], deeds := ["processes the MRI", "removes the MRI before it forwards the packet"] }]

/-- In both modes the UPF removes the MRI and uses it before the packet goes on to the UE. -/
abbrev upfTakesTheMriOut : Rule (SecurityStep "forwards to the UE an end-to-end packet that came with MRI") where
  sources := [⟨"33.501", "18.2.1"⟩, ⟨"33.501", "18.2.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.inCase upfTakesTheMriOutCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "processes the MRI", done := true }
  broken := { roles := ["UPF"], deed := "processes the MRI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfTakesTheMriOut.watch : Watch upfTakesTheMriOut where read := onOccasion "forwards to the UE an end-to-end packet that came with MRI" upfTakesTheMriOutCases

def optionCarriesTheMriCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy"], deeds := ["transports the DL UDP media packets in a Connect-UDP tunnel", "carries the encrypted MRI in a UDP option of the outer UDP datagram"] }]

/-- With UDP options, a connect-UDP tunnel has the encrypted packet for the UE in its inner datagram, and the MRI, encrypted, in an option of the outer one. -/
abbrev optionCarriesTheMri : Rule (SecurityStep "sends MRI with UDP options") where
  sources := [⟨"33.501", "18.3"⟩]
  strength := .must
  actors := ["AS", "AS proxy"]
  applies x := x.inCase optionCarriesTheMriCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "transports the DL UDP media packets in a Connect-UDP tunnel", done := true }
  broken := { roles := ["AS"], deed := "transports the DL UDP media packets in a Connect-UDP tunnel", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionCarriesTheMri.watch : Watch optionCarriesTheMri where read := onOccasion "sends MRI with UDP options" optionCarriesTheMriCases

/-! ## Media related information: Forwarded mode (33.501 18.2.3 to 18.2.7) -/

def forwardedModeMayBeUsedCases : List SecurityCase :=
  [{ who := ["UPF", "AS proxy"], deeds := ["uses the Forwarded mode"] }]

/-- For QUIC traffic between the server and the UE, the Forwarded mode can spare a second encryption. -/
abbrev forwardedModeMayBeUsed : Rule (SecurityStep "sends MRI for end-to-end QUIC traffic") where
  sources := [⟨"33.501", "18.2.3"⟩]
  strength := .may
  actors := ["UPF", "AS proxy"]
  applies x := x.inCase forwardedModeMayBeUsedCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "uses the Forwarded mode", done := true }
  broken := { roles := ["UPF"], deed := "uses the Forwarded mode", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardedModeMayBeUsed.watch : Watch forwardedModeMayBeUsed where read := onOccasion "sends MRI for end-to-end QUIC traffic" forwardedModeMayBeUsedCases

def transformIsNegotiatedCases : List SecurityCase :=
  [{ who := ["UPF", "AS proxy"], deeds := ["negotiates the packet transform in the CONNECT request", "names the packet transform 3GPP_MRI_AESCCM_8"] }]

/-- The transform is negotiated in the CONNECT request, under the name 3GPP_MRI_AESCCM_8. -/
abbrev transformIsNegotiated : Rule (SecurityStep "negotiates the Forwarded mode") where
  sources := [⟨"33.501", "18.2.3"⟩]
  strength := .must
  actors := ["UPF", "AS proxy"]
  applies x := x.inCase transformIsNegotiatedCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "negotiates the packet transform in the CONNECT request", done := true }
  broken := { roles := ["UPF"], deed := "negotiates the packet transform in the CONNECT request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transformIsNegotiated.watch : Watch transformIsNegotiated where read := onOccasion "negotiates the Forwarded mode" transformIsNegotiatedCases

def mriIsAppendedCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy"], so := ["there is MRI"], deeds := ["appends the MRI to the packet and encrypts it according to the negotiated transform", "adds the MRI Length field with the length of the protected MRI and its tag", "adds the Nonce Counter field with the 16 least significant bits of the counter", "adds the Protected MRI field with the output of the AEAD"] }]

/-- The sender encrypts the MRI as the transform says and appends it to the packet. -/
abbrev mriIsAppended : Rule (SecurityStep "sends a packet in Forwarded mode") where
  sources := [⟨"33.501", "18.2.3"⟩]
  strength := .must
  actors := ["AS", "AS proxy"]
  applies x := x.inCase mriIsAppendedCases
  demands x := x.done = true
  respected := { roles := ["AS"], facts := [("there is MRI", true)], deed := "appends the MRI to the packet and encrypts it according to the negotiated transform", done := true }
  broken := { roles := ["AS"], facts := [("there is MRI", true)], deed := "appends the MRI to the packet and encrypts it according to the negotiated transform", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mriIsAppended.watch : Watch mriIsAppended where read := onOccasion "sends a packet in Forwarded mode" mriIsAppendedCases

def noMriHasLengthZeroCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy"], no := ["there is MRI"], deeds := ["sets the MRI Length field to 0"] }]

/-- Without MRI, the length field is there with the value 0. -/
abbrev noMriHasLengthZero : Rule (SecurityStep "sends a packet in Forwarded mode") where
  sources := [⟨"33.501", "18.2.3"⟩]
  strength := .must
  actors := ["AS", "AS proxy"]
  applies x := x.inCase noMriHasLengthZeroCases
  demands x := x.done = true
  respected := { roles := ["AS"], facts := [("there is MRI", false)], deed := "sets the MRI Length field to 0", done := true }
  broken := { roles := ["AS"], facts := [("there is MRI", false)], deed := "sets the MRI Length field to 0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMriHasLengthZero.watch : Watch noMriHasLengthZero where read := onOccasion "sends a packet in Forwarded mode" noMriHasLengthZeroCases

def noMriHasNoOtherFieldCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy"], no := ["there is MRI"], deeds := ["adds the Nonce Counter field with the 16 least significant bits of the counter", "adds the Protected MRI field with the output of the AEAD"] }]

/-- No other field is added then. -/
abbrev noMriHasNoOtherField : Rule (SecurityStep "sends a packet in Forwarded mode") where
  sources := [⟨"33.501", "18.2.3"⟩]
  strength := .must
  actors := ["AS", "AS proxy"]
  applies x := x.inCase noMriHasNoOtherFieldCases
  demands x := x.done = false
  respected := { roles := ["AS"], facts := [("there is MRI", false)], deed := "adds the Nonce Counter field with the 16 least significant bits of the counter", done := false }
  broken := { roles := ["AS"], facts := [("there is MRI", false)], deed := "adds the Nonce Counter field with the 16 least significant bits of the counter", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMriHasNoOtherField.watch : Watch noMriHasNoOtherField where read := onOccasion "sends a packet in Forwarded mode" noMriHasNoOtherFieldCases

def connectionIdIsReplacedCases : List SecurityCase :=
  [{ who := ["AS proxy"], deeds := ["replaces the Connection ID with the VCID", "rewrites the IP/UDP header so that the packet arrives at the UPF"] }]

/-- The proxy puts the VCID in place of the connection ID and rewrites the headers of IP and UDP towards the UPF. -/
abbrev connectionIdIsReplaced : Rule (SecurityStep "sends a packet in Forwarded mode") where
  sources := [⟨"33.501", "18.2.3"⟩]
  strength := .must
  actors := ["AS proxy"]
  applies x := x.inCase connectionIdIsReplacedCases
  demands x := x.done = true
  respected := { roles := ["AS proxy"], deed := "replaces the Connection ID with the VCID", done := true }
  broken := { roles := ["AS proxy"], deed := "replaces the Connection ID with the VCID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionIdIsReplaced.watch : Watch connectionIdIsReplaced where read := onOccasion "sends a packet in Forwarded mode" connectionIdIsReplacedCases

def upfDecryptsTheMriCases : List SecurityCase :=
  [{ who := ["UPF"], deeds := ["decrypts the MRI"] }]

/-- The UPF decrypts the MRI. -/
abbrev upfDecryptsTheMri : Rule (SecurityStep "receives a packet with MRI in Forwarded mode") where
  sources := [⟨"33.501", "18.2.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.inCase upfDecryptsTheMriCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "decrypts the MRI", done := true }
  broken := { roles := ["UPF"], deed := "decrypts the MRI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfDecryptsTheMri.watch : Watch upfDecryptsTheMri where read := onOccasion "receives a packet with MRI in Forwarded mode" upfDecryptsTheMriCases

def forwardedModeHasItsOwnContextCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy", "UPF"], deeds := ["uses a security context separate from that of the QUIC tunnel", "uses AES with 128-bit keys in CCM mode", "truncates the integrity tag to 64 bits", "uses unique keys per direction"] }]

/-- The context is not that of the QUIC tunnel. The algorithm is AES in CCM mode with keys of 128 bits and a tag cut to 64 bits, and each direction has keys of its own. -/
abbrev forwardedModeHasItsOwnContext : Rule (SecurityStep "protects MRI in Forwarded mode") where
  sources := [⟨"33.501", "18.2.4"⟩]
  strength := .must
  actors := ["AS", "AS proxy", "UPF"]
  applies x := x.inCase forwardedModeHasItsOwnContextCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "uses a security context separate from that of the QUIC tunnel", done := true }
  broken := { roles := ["AS"], deed := "uses a security context separate from that of the QUIC tunnel", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardedModeHasItsOwnContext.watch : Watch forwardedModeHasItsOwnContext where read := onOccasion "protects MRI in Forwarded mode" forwardedModeHasItsOwnContextCases

def mriKeyIsExportedCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy", "UPF"], deeds := ["extracts the key from the QUIC connection with the TLS 1.3 key exporter of RFC 8446", "uses the label EXPORTER_3GPP_MRI_AESCCM_8", "uses the VCID followed by the 40 most significant bits of the counter as context", "uses a key length of 16 bytes"] }]

/-- The key, of 16 octets, comes from the QUIC connection by the exporter of TLS 1.3. The label is EXPORTER_3GPP_MRI_AESCCM_8, and the context the VCID followed by the 40 high bits of the counter. -/
abbrev mriKeyIsExported : Rule (SecurityStep "derives a key for MRI in Forwarded mode") where
  sources := [⟨"33.501", "18.2.5"⟩]
  strength := .must
  actors := ["AS", "AS proxy", "UPF"]
  applies x := x.inCase mriKeyIsExportedCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "extracts the key from the QUIC connection with the TLS 1.3 key exporter of RFC 8446", done := true }
  broken := { roles := ["AS"], deed := "extracts the key from the QUIC connection with the TLS 1.3 key exporter of RFC 8446", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mriKeyIsExported.watch : Watch mriKeyIsExported where read := onOccasion "derives a key for MRI in Forwarded mode" mriKeyIsExportedCases

def mriKeyIsRenewedCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy", "UPF"], deeds := ["exports a new key"] }]

/-- A new key is exported after 2^24 uses. -/
abbrev mriKeyIsRenewed : Rule (SecurityStep "has used a key for MRI 2^24 times") where
  sources := [⟨"33.501", "18.2.5"⟩]
  strength := .must
  actors := ["AS", "AS proxy", "UPF"]
  applies x := x.inCase mriKeyIsRenewedCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "exports a new key", done := true }
  broken := { roles := ["AS"], deed := "exports a new key", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mriKeyIsRenewed.watch : Watch mriKeyIsRenewed where read := onOccasion "has used a key for MRI 2^24 times" mriKeyIsRenewedCases

def mriNonceIsMadeCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy", "UPF"], deeds := ["creates a 96-bit nonce from the 32 least significant bits of the VCID followed by the 64-bit counter"] }]

/-- The nonce of each invocation has 96 bits: the 32 low bits of the VCID, then the 64 bits of the counter. -/
abbrev mriNonceIsMade : Rule (SecurityStep "invokes AES for MRI in Forwarded mode") where
  sources := [⟨"33.501", "18.2.6"⟩]
  strength := .must
  actors := ["AS", "AS proxy", "UPF"]
  applies x := x.inCase mriNonceIsMadeCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "creates a 96-bit nonce from the 32 least significant bits of the VCID followed by the 64-bit counter", done := true }
  broken := { roles := ["AS"], deed := "creates a 96-bit nonce from the 32 least significant bits of the VCID followed by the 64-bit counter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mriNonceIsMade.watch : Watch mriNonceIsMade where read := onOccasion "invokes AES for MRI in Forwarded mode" mriNonceIsMadeCases

def mriCounterStartsAtZeroCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy"], deeds := ["initializes the 64-bit counter to 0"] }]

/-- For each VCID the counter of 64 bits starts at 0. -/
abbrev mriCounterStartsAtZero : Rule (SecurityStep "starts to use a VCID") where
  sources := [⟨"33.501", "18.2.3"⟩]
  strength := .must
  actors := ["AS", "AS proxy"]
  applies x := x.inCase mriCounterStartsAtZeroCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "initializes the 64-bit counter to 0", done := true }
  broken := { roles := ["AS"], deed := "initializes the 64-bit counter to 0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mriCounterStartsAtZero.watch : Watch mriCounterStartsAtZero where read := onOccasion "starts to use a VCID" mriCounterStartsAtZeroCases

def mriCounterGoesUpCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy"], deeds := ["increments the 64-bit counter of the VCID by one"] }]

/-- Each protected payload adds one. -/
abbrev mriCounterGoesUp : Rule (SecurityStep "has protected a payload with the packet transform") where
  sources := [⟨"33.501", "18.2.3"⟩]
  strength := .must
  actors := ["AS", "AS proxy"]
  applies x := x.inCase mriCounterGoesUpCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "increments the 64-bit counter of the VCID by one", done := true }
  broken := { roles := ["AS"], deed := "increments the 64-bit counter of the VCID by one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mriCounterGoesUp.watch : Watch mriCounterGoesUp where read := onOccasion "has protected a payload with the packet transform" mriCounterGoesUpCases

def wrappedCounterIsSentCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy"], deeds := ["sends the full 64-bit counter reliably on the corresponding HTTP/3 QUIC stream"] }]

/-- Whenever the 16 low bits wrap, the whole counter is sent reliably on the HTTP/3 stream that belongs to it. -/
abbrev wrappedCounterIsSent : Rule (SecurityStep "sees the 16-bit counter of a VCID wrap") where
  sources := [⟨"33.501", "18.2.6"⟩]
  strength := .must
  actors := ["AS", "AS proxy"]
  applies x := x.inCase wrappedCounterIsSentCases
  demands x := x.done = true
  respected := { roles := ["AS"], deed := "sends the full 64-bit counter reliably on the corresponding HTTP/3 QUIC stream", done := true }
  broken := { roles := ["AS"], deed := "sends the full 64-bit counter reliably on the corresponding HTTP/3 QUIC stream", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrappedCounterIsSent.watch : Watch wrappedCounterIsSent where read := onOccasion "sees the 16-bit counter of a VCID wrap" wrappedCounterIsSentCases

def mriCounterIsAcceptedOnceCases : List SecurityCase :=
  [{ who := ["UPF"], deeds := ["discards the e2e packet"] }]

/-- The receiver, which is the UPF for traffic to the UE, accepts each value once: on a second use it discards the packet. -/
abbrev mriCounterIsAcceptedOnce : Rule (SecurityStep "receives a counter value of a VCID that it has accepted before") where
  sources := [⟨"33.501", "18.2.6"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.inCase mriCounterIsAcceptedOnceCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "discards the e2e packet", done := true }
  broken := { roles := ["UPF"], deed := "discards the e2e packet", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mriCounterIsAcceptedOnce.watch : Watch mriCounterIsAcceptedOnce where read := onOccasion "receives a counter value of a VCID that it has accepted before" mriCounterIsAcceptedOnceCases

def reusedCounterIsNotForwardedCases : List SecurityCase :=
  [{ who := ["UPF"], deeds := ["accepts the counter", "forwards the e2e packet"] }]

/-- The packet does not go on to the UE. -/
abbrev reusedCounterIsNotForwarded : Rule (SecurityStep "receives a counter value of a VCID that it has accepted before") where
  sources := [⟨"33.501", "18.2.6"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.inCase reusedCounterIsNotForwardedCases
  demands x := x.done = false
  respected := { roles := ["UPF"], deed := "accepts the counter", done := false }
  broken := { roles := ["UPF"], deed := "accepts the counter", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reusedCounterIsNotForwarded.watch : Watch reusedCounterIsNotForwarded where read := onOccasion "receives a counter value of a VCID that it has accepted before" reusedCounterIsNotForwardedCases

def vcidIsNotReusedCases : List SecurityCase :=
  [{ who := ["AS", "AS proxy", "UPF"], so := ["the value was used before on this connection"], deeds := ["uses the value"] }]

/-- A VCID that served once in this connection does not serve again in it. -/
abbrev vcidIsNotReused : Rule (SecurityStep "chooses a VCID for a QUIC connection of an HTTP/3 session") where
  sources := [⟨"33.501", "18.2.7"⟩]
  strength := .must
  actors := ["AS", "AS proxy", "UPF"]
  applies x := x.inCase vcidIsNotReusedCases
  demands x := x.done = false
  respected := { roles := ["AS"], facts := [("the value was used before on this connection", true)], deed := "uses the value", done := false }
  broken := { roles := ["AS"], facts := [("the value was used before on this connection", true)], deed := "uses the value", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vcidIsNotReused.watch : Watch vcidIsNotReused where read := onOccasion "chooses a VCID for a QUIC connection of an HTTP/3 session" vcidIsNotReusedCases

end FiveG.Security
