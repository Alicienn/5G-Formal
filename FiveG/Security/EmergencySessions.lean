import FiveG.Security.Events

/-! IMS emergency sessions, with and without authentication (33.501 10).
"NULL algorithms" are NIA0 and NEA0. Which kind of emergency request a network serves is set by its operator; the rules say what the nodes do with this policy. That a UE knows its own intent, and the AMF that of the UE, shows in no event. The rules of 6.7 and 5 on the null algorithms, in `AlgorithmChoice.lean`, lead to this clause. -/
namespace FiveG.Security

/-! ## Authenticated emergency sessions (33.501 10.2.1.1, 10.2.1.2) -/

def deregisteredUeRegistersNormallyCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["initiates a normal initial registration"] },
   { who := ["UE"], so := ["the normal registration succeeded"], deeds := ["initiates the UE requested PDU session establishment of 23.502"] }]

/-- A UE that is not registered begins with a normal initial registration. Once this has succeeded, it asks for the PDU session of the emergency services. -/
abbrev deregisteredUeRegistersNormally : Rule (SecurityStep "wants an emergency session with a valid subscription while it is in RM-DEREGISTERED") where
  sources := [⟨"33.501", "10.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deregisteredUeRegistersNormallyCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "initiates a normal initial registration", done := true }
  broken := { roles := ["UE"], deed := "initiates a normal initial registration", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregisteredUeRegistersNormally.watch : Watch deregisteredUeRegistersNormally where read := onOccasion "wants an emergency session with a valid subscription while it is in RM-DEREGISTERED" deregisteredUeRegistersNormallyCases

def noEmergencySessionBeforeTheRegistrationCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the normal registration succeeded"], deeds := ["initiates the UE requested PDU session establishment of 23.502"] }]

/-- The PDU session waits for this success. -/
abbrev noEmergencySessionBeforeTheRegistration : Rule (SecurityStep "wants an emergency session with a valid subscription while it is in RM-DEREGISTERED") where
  sources := [⟨"33.501", "10.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEmergencySessionBeforeTheRegistrationCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the normal registration succeeded", false)], deed := "initiates the UE requested PDU session establishment of 23.502", done := false }
  broken := { roles := ["UE"], facts := [("the normal registration succeeded", false)], deed := "initiates the UE requested PDU session establishment of 23.502", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEmergencySessionBeforeTheRegistration.watch : Watch noEmergencySessionBeforeTheRegistration where read := onOccasion "wants an emergency session with a valid subscription while it is in RM-DEREGISTERED" noEmergencySessionBeforeTheRegistrationCases

def registrationAuthenticatesTheUeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["authenticates the UE", "applies the security mode control procedure for NAS"] },
   { who := ["gNB"], deeds := ["applies the security mode control procedure for AS"] }]

/-- The registration authenticates the UE, and the security mode control procedure sets up the security of NAS and of the access stratum. -/
abbrev registrationAuthenticatesTheUe : Rule (SecurityStep "registers a UE with a valid subscription that will ask for emergency services") where
  sources := [⟨"33.501", "10.2.1.1"⟩, ⟨"33.501", "10.2.1.2"⟩]
  strength := .must
  actors := ["AMF", "gNB"]
  applies x := x.inCase registrationAuthenticatesTheUeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "authenticates the UE", done := true }
  broken := { roles := ["AMF"], deed := "authenticates the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationAuthenticatesTheUe.watch : Watch registrationAuthenticatesTheUe where read := onOccasion "registers a UE with a valid subscription that will ask for emergency services" registrationAuthenticatesTheUeCases

def asContextIsSetUpByTheAmfCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the NGAP Initial Context Setup message for the AS security context"] }]

/-- The AMF has the AS security context set up by the NGAP INITIAL CONTEXT SETUP. -/
abbrev asContextIsSetUpByTheAmf : Rule (SecurityStep "serves an authenticated UE that asks for emergency services") where
  sources := [⟨"33.501", "10.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase asContextIsSetUpByTheAmfCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the NGAP Initial Context Setup message for the AS security context", done := true }
  broken := { roles := ["AMF"], deed := "sends the NGAP Initial Context Setup message for the AS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asContextIsSetUpByTheAmf.watch : Watch asContextIsSetUpByTheAmf where read := onOccasion "serves an authenticated UE that asks for emergency services" asContextIsSetUpByTheAmfCases

def authenticatedUeMayBeCheckedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["decides to re-authenticate the UE"] }]

/-- The AMF may authenticate again a UE that is registered. -/
abbrev authenticatedUeMayBeChecked : Rule (SecurityStep "receives a request for an emergency PDU session from a registered UE") where
  sources := [⟨"33.501", "10.2.1.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase authenticatedUeMayBeCheckedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "decides to re-authenticate the UE", done := true }
  broken := { roles := ["AMF"], deed := "decides to re-authenticate the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticatedUeMayBeChecked.watch : Watch authenticatedUeMayBeChecked where read := onOccasion "receives a request for an emergency PDU session from a registered UE" authenticatedUeMayBeCheckedCases

def redirectionIsProtectedCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["protects the redirect command with the AS security context of the UE"] }]

/-- The command that redirects the UE is protected by its AS security context. -/
abbrev redirectionIsProtected : Rule (SecurityStep "redirects a UE to E-UTRAN for emergency services") where
  sources := [⟨"33.501", "10.2.1.1"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase redirectionIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "protects the redirect command with the AS security context of the UE", done := true }
  broken := { roles := ["gNB"], deed := "protects the redirect command with the AS security context of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionIsProtected.watch : Watch redirectionIsProtected where read := onOccasion "redirects a UE to E-UTRAN for emergency services" redirectionIsProtectedCases

def emergencyBearersHaveIntegrityCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], deeds := ["applies integrity protection as for normal bearers"] }]

/-- Integrity protection is applied to these bearers as to normal ones. -/
abbrev emergencyBearersHaveIntegrity : Rule (SecurityStep "has emergency bearers of an authenticated UE") where
  sources := [⟨"33.501", "10.2.1.2"⟩]
  strength := .must
  actors := ["UE", "gNB"]
  applies x := x.inCase emergencyBearersHaveIntegrityCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "applies integrity protection as for normal bearers", done := true }
  broken := { roles := ["UE"], deed := "applies integrity protection as for normal bearers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyBearersHaveIntegrity.watch : Watch emergencyBearersHaveIntegrity where read := onOccasion "has emergency bearers of an authenticated UE" emergencyBearersHaveIntegrityCases

def emergencyBearersMayBeCipheredCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], deeds := ["applies ciphering as for normal bearers"] }]

/-- Ciphering is an option, as for normal bearers. -/
abbrev emergencyBearersMayBeCiphered : Rule (SecurityStep "has emergency bearers of an authenticated UE") where
  sources := [⟨"33.501", "10.2.1.2"⟩]
  strength := .may
  actors := ["UE", "gNB"]
  applies x := x.inCase emergencyBearersMayBeCipheredCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "applies ciphering as for normal bearers", done := true }
  broken := { roles := ["UE"], deed := "applies ciphering as for normal bearers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyBearersMayBeCiphered.watch : Watch emergencyBearersMayBeCiphered where read := onOccasion "has emergency bearers of an authenticated UE" emergencyBearersMayBeCipheredCases

def failedAuthenticationIsAnyFailureCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["treats the failure as in any registration"] }]

/-- A failure of the authentication is treated as in any registration. -/
abbrev failedAuthenticationIsAnyFailure : Rule (SecurityStep "sees the authentication fail in the normal registration of a UE that wants emergency services") where
  sources := [⟨"33.501", "10.2.1.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase failedAuthenticationIsAnyFailureCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "treats the failure as in any registration", done := true }
  broken := { roles := ["UE"], deed := "treats the failure as in any registration", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedAuthenticationIsAnyFailure.watch : Watch failedAuthenticationIsAnyFailure where read := onOccasion "sees the authentication fail in the normal registration of a UE that wants emergency services" failedAuthenticationIsAnyFailureCases

def brokenProtectionIsTreatedAsUsualCases : List SecurityCase :=
  [{ who := ["UE", "AMF", "gNB"], deeds := ["treats the failure as for a normal bearer"] }]

/-- So is a failure of integrity or ciphering, of NAS or of the access stratum, in a protected emergency session: as for a normal bearer. -/
abbrev brokenProtectionIsTreatedAsUsual : Rule (SecurityStep "finds a failure of integrity or ciphering during a protected emergency session") where
  sources := [⟨"33.501", "10.2.1.2"⟩]
  strength := .must
  actors := ["UE", "AMF", "gNB"]
  applies x := x.inCase brokenProtectionIsTreatedAsUsualCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "treats the failure as for a normal bearer", done := true }
  broken := { roles := ["UE"], deed := "treats the failure as for a normal bearer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def brokenProtectionIsTreatedAsUsual.watch : Watch brokenProtectionIsTreatedAsUsual where read := onOccasion "finds a failure of integrity or ciphering during a protected emergency session" brokenProtectionIsTreatedAsUsualCases

/-! ## A registered UE that asks for an emergency session (33.501 10.2.1.1, 10.2.1.3) -/

def registeredUeKeepsItsContextCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["initiates the UE requested PDU session establishment of 23.501 5.16.4", "protects NAS with the current 5G security context", "protects RRC with the current 5G security context", "protects UP traffic with the current 5G security context"] }]

/-- The UE asks for a PDU session, and protects with its current 5G security context this request, RRC and user data. -/
abbrev registeredUeKeepsItsContext : Rule (SecurityStep "sets up an emergency session while it is in RM-REGISTERED") where
  sources := [⟨"33.501", "10.2.1.1"⟩, ⟨"33.501", "10.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registeredUeKeepsItsContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "initiates the UE requested PDU session establishment of 23.501 5.16.4", done := true }
  broken := { roles := ["UE"], deed := "initiates the UE requested PDU session establishment of 23.501 5.16.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredUeKeepsItsContext.watch : Watch registeredUeKeepsItsContext where read := onOccasion "sets up an emergency session while it is in RM-REGISTERED" registeredUeKeepsItsContextCases

def validRequestMayBeAcceptedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it validated the request with the current 5G security context"], deeds := ["accepts the request and sets up a PDU session"] }]

/-- If the AMF validates the request with this context, it may accept it and have the session set up. -/
abbrev validRequestMayBeAccepted : Rule (SecurityStep "receives a request for an emergency PDU session from a registered UE") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase validRequestMayBeAcceptedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it validated the request with the current 5G security context", true)], deed := "accepts the request and sets up a PDU session", done := true }
  broken := { roles := ["AMF"], facts := [("it validated the request with the current 5G security context", true)], deed := "accepts the request and sets up a PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validRequestMayBeAccepted.watch : Watch validRequestMayBeAccepted where read := onOccasion "receives a request for an emergency PDU session from a registered UE" validRequestMayBeAcceptedCases

def invalidRequestIsNotAcceptedCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it validated the request with the current 5G security context"], deeds := ["accepts the request and sets up a PDU session"] }]

/-- A request that this context does not validate is not accepted in this way. -/
abbrev invalidRequestIsNotAccepted : Rule (SecurityStep "receives a request for an emergency PDU session from a registered UE") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase invalidRequestIsNotAcceptedCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it validated the request with the current 5G security context", false)], deed := "accepts the request and sets up a PDU session", done := false }
  broken := { roles := ["AMF"], facts := [("it validated the request with the current 5G security context", false)], deed := "accepts the request and sets up a PDU session", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidRequestIsNotAccepted.watch : Watch invalidRequestIsNotAccepted where read := onOccasion "receives a request for an emergency PDU session from a registered UE" invalidRequestIsNotAcceptedCases

def failedCheckWithoutPermissionCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], no := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["proceeds as for the initial registration error scenario of 6.1.3"] }]

/-- If the policy of the serving network has no place for sessions without authentication, the UE and the AMF go on as after the failure of an initial registration, in 6.1.3. -/
abbrev failedCheckWithoutPermission : Rule (SecurityStep "sees the re-authentication fail after a correctly protected request for emergency bearers") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase failedCheckWithoutPermissionCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the serving network policy allows unauthenticated emergency sessions", false)], deed := "proceeds as for the initial registration error scenario of 6.1.3", done := true }
  broken := { roles := ["UE"], facts := [("the serving network policy allows unauthenticated emergency sessions", false)], deed := "proceeds as for the initial registration error scenario of 6.1.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedCheckWithoutPermission.watch : Watch failedCheckWithoutPermission where read := onOccasion "sees the re-authentication fail after a correctly protected request for emergency bearers" failedCheckWithoutPermissionCases

def failedCheckWithPermissionCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["sets up the emergency bearers by 10.2.2 or with the current security context"] }]

/-- If the policy allows them, the bearers are set up in one of two ways: without authentication as in 10.2.2, or with the current security context. -/
abbrev failedCheckWithPermission : Rule (SecurityStep "sees the re-authentication fail after a correctly protected request for emergency bearers") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase failedCheckWithPermissionCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "sets up the emergency bearers by 10.2.2 or with the current security context", done := true }
  broken := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "sets up the emergency bearers by 10.2.2 or with the current security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedCheckWithPermission.watch : Watch failedCheckWithPermission where read := onOccasion "sees the re-authentication fail after a correctly protected request for emergency bearers" failedCheckWithPermissionCases

def nullAlgorithmsMayFollowCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["requests the use of the NULL algorithms as in 10.2.2.2"] }]

/-- In the first way the AMF asks for the NULL algorithms as 10.2.2.2 does, and the UE does not have to register again. -/
abbrev nullAlgorithmsMayFollow : Rule (SecurityStep "sees the re-authentication fail after a correctly protected request for emergency bearers") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase nullAlgorithmsMayFollowCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "requests the use of the NULL algorithms as in 10.2.2.2", done := true }
  broken := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "requests the use of the NULL algorithms as in 10.2.2.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullAlgorithmsMayFollow.watch : Watch nullAlgorithmsMayFollow where read := onOccasion "sees the re-authentication fail after a correctly protected request for emergency bearers" nullAlgorithmsMayFollowCases

def currentContextMayStayCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["continues using the current security context"] }]

/-- In the second way both keep the context. -/
abbrev currentContextMayStay : Rule (SecurityStep "sees the re-authentication fail after a correctly protected request for emergency bearers") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase currentContextMayStayCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "continues using the current security context", done := true }
  broken := { roles := ["UE"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "continues using the current security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentContextMayStay.watch : Watch currentContextMayStay where read := onOccasion "sees the re-authentication fail after a correctly protected request for emergency bearers" currentContextMayStayCases

def verifiedUeKeepsTheContextCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["continues using the current security context"] }]

/-- Whether the UE accepts the challenge or not, it stays with the current security context. -/
abbrev verifiedUeKeepsTheContext : Rule (SecurityStep "verifies an authentication that runs while an emergency PDU session is set up") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase verifiedUeKeepsTheContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "continues using the current security context", done := true }
  broken := { roles := ["UE"], deed := "continues using the current security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verifiedUeKeepsTheContext.watch : Watch verifiedUeKeepsTheContext where read := onOccasion "verifies an authentication that runs while an emergency PDU session is set up" verifiedUeKeepsTheContextCases

def refusalIsToldToTheAmfCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the verification succeeds"], deeds := ["sends a failure message to the AMF"] }]

/-- If its verification fails, it tells the AMF so by a failure message. -/
abbrev refusalIsToldToTheAmf : Rule (SecurityStep "verifies an authentication that runs while an emergency PDU session is set up") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase refusalIsToldToTheAmfCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the verification succeeds", false)], deed := "sends a failure message to the AMF", done := true }
  broken := { roles := ["UE"], facts := [("the verification succeeds", false)], deed := "sends a failure message to the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalIsToldToTheAmf.watch : Watch refusalIsToldToTheAmf where read := onOccasion "verifies an authentication that runs while an emergency PDU session is set up" refusalIsToldToTheAmfCases

def successIsNoFailureMessageCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the verification succeeds"], deeds := ["sends a failure message to the AMF"] }]

/-- A verification that succeeds brings no such message. -/
abbrev successIsNoFailureMessage : Rule (SecurityStep "verifies an authentication that runs while an emergency PDU session is set up") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase successIsNoFailureMessageCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the verification succeeds", true)], deed := "sends a failure message to the AMF", done := false }
  broken := { roles := ["UE"], facts := [("the verification succeeds", true)], deed := "sends a failure message to the AMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successIsNoFailureMessage.watch : Watch successIsNoFailureMessage where read := onOccasion "verifies an authentication that runs while an emergency PDU session is set up" successIsNoFailureMessageCases

def nullCommandIsAcceptedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the IMS emergency session progresses"], deeds := ["accepts the NAS Security Mode Command"] }]

/-- After such a failure, the UE accepts a command with the NULL algorithms for as long as the emergency session goes on. -/
abbrev nullCommandIsAccepted : Rule (SecurityStep "receives a NAS Security Mode Command that selects the NULL algorithms after it refused an authentication during the setup of an emergency PDU session") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullCommandIsAcceptedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the IMS emergency session progresses", true)], deed := "accepts the NAS Security Mode Command", done := true }
  broken := { roles := ["UE"], facts := [("the IMS emergency session progresses", true)], deed := "accepts the NAS Security Mode Command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullCommandIsAccepted.watch : Watch nullCommandIsAccepted where read := onOccasion "receives a NAS Security Mode Command that selects the NULL algorithms after it refused an authentication during the setup of an emergency PDU session" nullCommandIsAcceptedCases

def noRejectDuringTheEmergencyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["sends an Authentication Reject"] }]

/-- Where the policy allows sessions without authentication, it is advised that the AMF send no Authentication Reject. -/
abbrev noRejectDuringTheEmergency : Rule (SecurityStep "sees the verification of a UE fail while an emergency PDU session is set up") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase noRejectDuringTheEmergencyCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "sends an Authentication Reject", done := false }
  broken := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "sends an Authentication Reject", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRejectDuringTheEmergency.watch : Watch noRejectDuringTheEmergency where read := onOccasion "sees the verification of a UE fail while an emergency PDU session is set up" noRejectDuringTheEmergencyCases

def contextStaysAfterTheFailureCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["goes on with the current security context with the UE"] }]

/-- It is advised too that it keep the current security context with the UE. -/
abbrev contextStaysAfterTheFailure : Rule (SecurityStep "sees the verification of a UE fail while an emergency PDU session is set up") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase contextStaysAfterTheFailureCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "goes on with the current security context with the UE", done := true }
  broken := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "goes on with the current security context with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextStaysAfterTheFailure.watch : Watch contextStaysAfterTheFailure where read := onOccasion "sees the verification of a UE fail while an emergency PDU session is set up" contextStaysAfterTheFailureCases

def emergencyBearerUsesTheContextCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it received the EC Indication and the failure message"], deeds := ["continues using the current security context for the emergency bearer"] }]

/-- With both the emergency indication and the failure message of the UE, the AMF has to keep the current security context for the emergency bearer. -/
abbrev emergencyBearerUsesTheContext : Rule (SecurityStep "sees the verification of a UE fail while an emergency PDU session is set up") where
  sources := [⟨"33.501", "10.2.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase emergencyBearerUsesTheContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it received the EC Indication and the failure message", true)], deed := "continues using the current security context for the emergency bearer", done := true }
  broken := { roles := ["AMF"], facts := [("it received the EC Indication and the failure message", true)], deed := "continues using the current security context for the emergency bearer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyBearerUsesTheContext.watch : Watch emergencyBearerUsesTheContext where read := onOccasion "sees the verification of a UE fail while an emergency PDU session is set up" emergencyBearerUsesTheContextCases

/-! ## Sessions without authentication: who is let in (33.501 10.2.2.1, 10.2.2.2) -/

def ueWithASupiIsLetInCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the policy requires a SUPI and leaves the authentication optional", "the UE gave a SUPI"], deeds := ["grants access to the UE", "retains the unauthenticated SUPI for the record"] },
   { who := ["AMF"], so := ["the policy allows all UEs", "the UE gave a SUPI"], deeds := ["grants access to the UE", "retains the unauthenticated SUPI for the record"] }]

/-- Under a policy that requires a SUPI and leaves the authentication optional, and under one that takes every UE, a UE with a SUPI is let in though its authentication failed. The SUPI, not authenticated, is kept for the record. -/
abbrev ueWithASupiIsLetIn : Rule (SecurityStep "sees the authentication fail for a UE that asks for emergency services without being authenticated") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ueWithASupiIsLetInCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the policy requires a SUPI and leaves the authentication optional", true), ("the UE gave a SUPI", true)], deed := "grants access to the UE", done := true }
  broken := { roles := ["AMF"], facts := [("the policy requires a SUPI and leaves the authentication optional", true), ("the UE gave a SUPI", true)], deed := "grants access to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueWithASupiIsLetIn.watch : Watch ueWithASupiIsLetIn where read := onOccasion "sees the authentication fail for a UE that asks for emergency services without being authenticated" ueWithASupiIsLetInCases

def ueWithoutASupiNeedsThePolicyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the policy allows all UEs"], deeds := ["admits the UE with only a PEI"] }]

/-- A UE with only a PEI is let in under the second policy. -/
abbrev ueWithoutASupiNeedsThePolicy : Rule (SecurityStep "receives an emergency request from a UE that has only a PEI") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ueWithoutASupiNeedsThePolicyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the policy allows all UEs", true)], deed := "admits the UE with only a PEI", done := true }
  broken := { roles := ["AMF"], facts := [("the policy allows all UEs", true)], deed := "admits the UE with only a PEI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueWithoutASupiNeedsThePolicy.watch : Watch ueWithoutASupiNeedsThePolicy where read := onOccasion "receives an emergency request from a UE that has only a PEI" ueWithoutASupiNeedsThePolicyCases

def ueWithoutASupiIsRejectedCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the policy allows all UEs"], deeds := ["admits the UE with only a PEI"] }]

/-- Under every other policy it is not. -/
abbrev ueWithoutASupiIsRejected : Rule (SecurityStep "receives an emergency request from a UE that has only a PEI") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ueWithoutASupiIsRejectedCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the policy allows all UEs", false)], deed := "admits the UE with only a PEI", done := false }
  broken := { roles := ["AMF"], facts := [("the policy allows all UEs", false)], deed := "admits the UE with only a PEI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueWithoutASupiIsRejected.watch : Watch ueWithoutASupiIsRejected where read := onOccasion "receives an emergency request from a UE that has only a PEI" ueWithoutASupiIsRejectedCases

def peiIdentifiesTheUeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["uses the PEI to identify the UE"] }]

/-- In the network, the PEI identifies such a UE. -/
abbrev peiIdentifiesTheUe : Rule (SecurityStep "serves a UE in an unauthenticated emergency session") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase peiIdentifiesTheUeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "uses the PEI to identify the UE", done := true }
  broken := { roles := ["AMF"], deed := "uses the PEI to identify the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiIdentifiesTheUe.watch : Watch peiIdentifiesTheUe where read := onOccasion "serves a UE in an unauthenticated emergency session" peiIdentifiesTheUeCases

def limitedUeAsksByEmergencyRegistrationCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is in limited service state"], deeds := ["initiates an Emergency Registration"] },
   { who := ["UE"], so := ["it had registered for normal services before"], no := ["the serving network can authenticate it"], deeds := ["initiates an Emergency Registration"] }]

/-- A UE in limited service state registers with the indication that it is for emergency services. So does one that had normal service before and that the serving network cannot authenticate any more. -/
abbrev limitedUeAsksByEmergencyRegistration : Rule (SecurityStep "wants emergency services without normal service") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase limitedUeAsksByEmergencyRegistrationCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is in limited service state", true)], deed := "initiates an Emergency Registration", done := true }
  broken := { roles := ["UE"], facts := [("it is in limited service state", true)], deed := "initiates an Emergency Registration", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitedUeAsksByEmergencyRegistration.watch : Watch limitedUeAsksByEmergencyRegistration where read := onOccasion "wants emergency services without normal service" limitedUeAsksByEmergencyRegistrationCases

def emergencyServiceIsConfigurableCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["can be configured to allow or reject emergency registration requests", "can be configured to allow or refuse bearers to unauthenticated UEs for emergency sessions"] }]

/-- One can configure whether the network accepts emergency registrations, and whether it lets UEs without authentication have bearers for an emergency session. -/
abbrev emergencyServiceIsConfigurable : Rule (SecurityStep "is set up by its operator for emergency registrations") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase emergencyServiceIsConfigurableCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "can be configured to allow or reject emergency registration requests", done := true }
  broken := { roles := ["AMF"], deed := "can be configured to allow or reject emergency registration requests", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyServiceIsConfigurable.watch : Watch emergencyServiceIsConfigurable where read := onOccasion "is set up by its operator for emergency registrations" emergencyServiceIsConfigurableCases

def emergencyUeMayBeAuthenticatedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["attempts to authenticate the UE"] }]

/-- The AMF may try to authenticate the UE. -/
abbrev emergencyUeMayBeAuthenticated : Rule (SecurityStep "receives an Emergency Registration Request") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase emergencyUeMayBeAuthenticatedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "attempts to authenticate the UE", done := true }
  broken := { roles := ["AMF"], deed := "attempts to authenticate the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyUeMayBeAuthenticated.watch : Watch emergencyUeMayBeAuthenticated where read := onOccasion "receives an Emergency Registration Request" emergencyUeMayBeAuthenticatedCases

def ueWaitsForTheCommandCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["waits for a NAS Security Mode Command"] }]

/-- If the authentication fails on the side of the UE, it waits for the NAS Security Mode Command that sets up a bearer without authentication. -/
abbrev ueWaitsForTheCommand : Rule (SecurityStep "sees the authentication fail on its side during its Emergency Registration") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueWaitsForTheCommandCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "waits for a NAS Security Mode Command", done := true }
  broken := { roles := ["UE"], deed := "waits for a NAS Security Mode Command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueWaitsForTheCommand.watch : Watch ueWaitsForTheCommand where read := onOccasion "sees the authentication fail on its side during its Emergency Registration" ueWaitsForTheCommandCases

def failureEndsWithoutPermissionCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], no := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["proceeds as with a normal initial registration"] }]

/-- Where the policy allows no session without authentication, both go on as in a normal initial registration. -/
abbrev failureEndsWithoutPermission : Rule (SecurityStep "sees the authentication fail in the serving network during an Emergency Registration") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase failureEndsWithoutPermissionCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the serving network policy allows unauthenticated emergency sessions", false)], deed := "proceeds as with a normal initial registration", done := true }
  broken := { roles := ["UE"], facts := [("the serving network policy allows unauthenticated emergency sessions", false)], deed := "proceeds as with a normal initial registration", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureEndsWithoutPermission.watch : Watch failureEndsWithoutPermission where read := onOccasion "sees the authentication fail in the serving network during an Emergency Registration" failureEndsWithoutPermissionCases

def bearersAreRefusedWithoutPermissionCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["rejects the setup of the unauthenticated emergency bearer"] }]

/-- The AMF then rejects the request for the emergency bearer. -/
abbrev bearersAreRefusedWithoutPermission : Rule (SecurityStep "sees the authentication fail in the serving network during an Emergency Registration") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase bearersAreRefusedWithoutPermissionCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", false)], deed := "rejects the setup of the unauthenticated emergency bearer", done := true }
  broken := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", false)], deed := "rejects the setup of the unauthenticated emergency bearer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearersAreRefusedWithoutPermission.watch : Watch bearersAreRefusedWithoutPermission where read := onOccasion "sees the authentication fail in the serving network during an Emergency Registration" bearersAreRefusedWithoutPermissionCases

def bearersAreSupportedWithPermissionCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["supports the setup of the unauthenticated emergency bearer"] }]

/-- Where it allows them, the AMF supports the setup of this bearer. -/
abbrev bearersAreSupportedWithPermission : Rule (SecurityStep "sees the authentication fail in the serving network during an Emergency Registration") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase bearersAreSupportedWithPermissionCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "supports the setup of the unauthenticated emergency bearer", done := true }
  broken := { roles := ["AMF"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "supports the setup of the unauthenticated emergency bearer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearersAreSupportedWithPermission.watch : Watch bearersAreSupportedWithPermission where read := onOccasion "sees the authentication fail in the serving network during an Emergency Registration" bearersAreSupportedWithPermissionCases

/-! ## Sessions without authentication: the NULL algorithms (33.501 10.2.2.1, 10.2.2.2) -/

def nullCommandComesRegardlessCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it can identify the subscriber"], deeds := ["sends a NAS Security Mode Command with the NULL algorithms regardless of what the UE supports"] },
   { who := ["AMF"], so := ["a SUPI is provided"], no := ["it can obtain an authentication vector"], deeds := ["sends a NAS Security Mode Command with the NULL algorithms regardless of what the UE supports"] },
   { who := ["AMF"], so := ["the verification of the UE was unsuccessful"], deeds := ["sends a NAS Security Mode Command with the NULL algorithms regardless of what the UE supports"] },
   { who := ["AMF"], so := ["it received an AUTHENTICATION FAILURE with a cause of 24.501 5.4.1.2.4.5 or 5.4.1.3.7"], deeds := ["sends a NAS Security Mode Command with the NULL algorithms regardless of what the UE supports"] }]

/-- The AMF sends a NAS Security Mode Command with the NULL algorithms, whatever the UE announced, in each of these cases: it cannot identify the subscriber; it has a SUPI but gets no authentication vector; its verification of the UE failed; the UE answered with an AUTHENTICATION FAILURE whose cause 24.501 has for this case. -/
abbrev nullCommandComesRegardless : Rule (SecurityStep "serves an Emergency Registration under a policy that allows unauthenticated emergency sessions") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nullCommandComesRegardlessCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it can identify the subscriber", false)], deed := "sends a NAS Security Mode Command with the NULL algorithms regardless of what the UE supports", done := true }
  broken := { roles := ["AMF"], facts := [("it can identify the subscriber", false)], deed := "sends a NAS Security Mode Command with the NULL algorithms regardless of what the UE supports", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullCommandComesRegardless.watch : Watch nullCommandComesRegardless where read := onOccasion "serves an Emergency Registration under a policy that allows unauthenticated emergency sessions" nullCommandComesRegardlessCases

def emergencyUeAcceptsNullCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it sent an Emergency Registration Request"], deeds := ["accepts the command with NEA0 and NIA0"] }]

/-- A UE that asked for an Emergency Registration accepts a command with these algorithms. -/
abbrev emergencyUeAcceptsNull : Rule (SecurityStep "receives a NAS Security Mode Command that selects NEA0 and NIA0") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyUeAcceptsNullCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it sent an Emergency Registration Request", true)], deed := "accepts the command with NEA0 and NIA0", done := true }
  broken := { roles := ["UE"], facts := [("it sent an Emergency Registration Request", true)], deed := "accepts the command with NEA0 and NIA0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyUeAcceptsNull.watch : Watch emergencyUeAcceptsNull where read := onOccasion "receives a NAS Security Mode Command that selects NEA0 and NIA0" emergencyUeAcceptsNullCases

def otherUeRefusesNullCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it sent an Emergency Registration Request", "it has an IMS emergency session"], deeds := ["accepts the command with NEA0 and NIA0"] }]

/-- This is an exception for emergencies: a UE with neither such a registration nor an emergency session does not accept them. -/
abbrev otherUeRefusesNull : Rule (SecurityStep "receives a NAS Security Mode Command that selects NEA0 and NIA0") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase otherUeRefusesNullCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it sent an Emergency Registration Request", false), ("it has an IMS emergency session", false)], deed := "accepts the command with NEA0 and NIA0", done := false }
  broken := { roles := ["UE"], facts := [("it sent an Emergency Registration Request", false), ("it has an IMS emergency session", false)], deed := "accepts the command with NEA0 and NIA0", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherUeRefusesNull.watch : Watch otherUeRefusesNull where read := onOccasion "receives a NAS Security Mode Command that selects NEA0 and NIA0" otherUeRefusesNullCases

def acceptedNullVoidsTheAuthenticationCases : List SecurityCase :=
  [{ who := ["UE"], so := ["a primary authentication was performed"], deeds := ["considers the primary authentication unsuccessful"] }]

/-- The UE then takes a primary authentication that ran as unsuccessful. -/
abbrev acceptedNullVoidsTheAuthentication : Rule (SecurityStep "has accepted a NAS Security Mode Command with NEA0 and NIA0 in its Emergency Registration") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase acceptedNullVoidsTheAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("a primary authentication was performed", true)], deed := "considers the primary authentication unsuccessful", done := true }
  broken := { roles := ["UE"], facts := [("a primary authentication was performed", true)], deed := "considers the primary authentication unsuccessful", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedNullVoidsTheAuthentication.watch : Watch acceptedNullVoidsTheAuthentication where read := onOccasion "has accepted a NAS Security Mode Command with NEA0 and NIA0 in its Emergency Registration" acceptedNullVoidsTheAuthenticationCases

def voidKausfIsNotStoredCases : List SecurityCase :=
  [{ who := ["UE"], so := ["a primary authentication was performed"], deeds := ["stores the newly generated KAUSF"] }]

/-- The new KAUSF is not stored. -/
abbrev voidKausfIsNotStored : Rule (SecurityStep "has accepted a NAS Security Mode Command with NEA0 and NIA0 in its Emergency Registration") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase voidKausfIsNotStoredCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("a primary authentication was performed", true)], deed := "stores the newly generated KAUSF", done := false }
  broken := { roles := ["UE"], facts := [("a primary authentication was performed", true)], deed := "stores the newly generated KAUSF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def voidKausfIsNotStored.watch : Watch voidKausfIsNotStored where read := onOccasion "has accepted a NAS Security Mode Command with NEA0 and NIA0 in its Emergency Registration" voidKausfIsNotStoredCases

def nullMarksTheStoredContextCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["marks the stored native 5G NAS security contexts as invalid"] }]

/-- With such a command, the ME marks as invalid each native 5G NAS security context stored on the USIM or in its non-volatile memory. -/
abbrev nullMarksTheStoredContext : Rule (SecurityStep "receives a NAS Security Mode Command that selects NEA0 and NIA0") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["ME"]
  applies x := x.inCase nullMarksTheStoredContextCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "marks the stored native 5G NAS security contexts as invalid", done := true }
  broken := { roles := ["ME"], deed := "marks the stored native 5G NAS security contexts as invalid", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullMarksTheStoredContext.watch : Watch nullMarksTheStoredContext where read := onOccasion "receives a NAS Security Mode Command that selects NEA0 and NIA0" nullMarksTheStoredContextCases

def nullContextIsNotStoredCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["updates the USIM or the non-volatile memory with the current 5G NAS security context"] }]

/-- The context in use does not go to the USIM or this memory, whatever other clauses say about storing it. -/
abbrev nullContextIsNotStored : Rule (SecurityStep "receives a NAS Security Mode Command that selects NEA0 and NIA0") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["ME"]
  applies x := x.inCase nullContextIsNotStoredCases
  demands x := x.done = false
  respected := { roles := ["ME"], deed := "updates the USIM or the non-volatile memory with the current 5G NAS security context", done := false }
  broken := { roles := ["ME"], deed := "updates the USIM or the non-volatile memory with the current 5G NAS security context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullContextIsNotStored.watch : Watch nullContextIsNotStored where read := onOccasion "receives a NAS Security Mode Command that selects NEA0 and NIA0" nullContextIsNotStoredCases

def wrappedCountKeepsTheConnectionCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["NIA0 is used"], no := ["a new KAMF was established before"], deeds := ["keeps the NAS connection"] }]

/-- With NIA0, a NAS COUNT that wraps around before there is a new KAMF does not end the NAS connection. -/
abbrev wrappedCountKeepsTheConnection : Rule (SecurityStep "sees the NAS COUNT wrap around") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase wrappedCountKeepsTheConnectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("NIA0 is used", true), ("a new KAMF was established before", false)], deed := "keeps the NAS connection", done := true }
  broken := { roles := ["UE"], facts := [("NIA0 is used", true), ("a new KAMF was established before", false)], deed := "keeps the NAS connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrappedCountKeepsTheConnection.watch : Watch wrappedCountKeepsTheConnection where read := onOccasion "sees the NAS COUNT wrap around" wrappedCountKeepsTheConnectionCases

def emergencyUserPlaneIsNotProtectedCases : List SecurityCase :=
  [{ who := ["SMF"], deeds := ["indicates Not Needed for UP confidentiality", "indicates Not Needed for UP integrity protection"] }]

/-- The SMF writes Not Needed for confidentiality and for integrity in the user plane policy that the ng-eNB or the gNB gets. -/
abbrev emergencyUserPlaneIsNotProtected : Rule (SecurityStep "sets up a PDU session that the AMF indicated as an unauthenticated emergency session") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase emergencyUserPlaneIsNotProtectedCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "indicates Not Needed for UP confidentiality", done := true }
  broken := { roles := ["SMF"], deed := "indicates Not Needed for UP confidentiality", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyUserPlaneIsNotProtected.watch : Watch emergencyUserPlaneIsNotProtected where read := onOccasion "sets up a PDU session that the AMF indicated as an unauthenticated emergency session" emergencyUserPlaneIsNotProtectedCases

/-! ## Sessions without authentication: keys and moves (33.501 10.2.2.1, 10.2.2.3) -/

def onlyNullWithoutAContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["runs with NIA0 and NEA0"] }]

/-- With no context in common, the AMF runs with NIA0 and NEA0. -/
abbrev onlyNullWithoutAContext : Rule (SecurityStep "serves an unauthenticated emergency session of a UE with which it shares no security context") where
  sources := [⟨"33.501", "10.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase onlyNullWithoutAContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "runs with NIA0 and NEA0", done := true }
  broken := { roles := ["AMF"], deed := "runs with NIA0 and NEA0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyNullWithoutAContext.watch : Watch onlyNullWithoutAContext where read := onOccasion "serves an unauthenticated emergency session of a UE with which it shares no security context" onlyNullWithoutAContextCases

def noOtherAlgorithmWithoutAContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["selects another algorithm than NIA0 and NEA0"] }]

/-- No other algorithm is possible. -/
abbrev noOtherAlgorithmWithoutAContext : Rule (SecurityStep "serves an unauthenticated emergency session of a UE with which it shares no security context") where
  sources := [⟨"33.501", "10.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noOtherAlgorithmWithoutAContextCases
  demands x := x.done = false
  respected := { roles := ["AMF"], deed := "selects another algorithm than NIA0 and NEA0", done := false }
  broken := { roles := ["AMF"], deed := "selects another algorithm than NIA0 and NEA0", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherAlgorithmWithoutAContext.watch : Watch noOtherAlgorithmWithoutAContext where read := onOccasion "serves an unauthenticated emergency session of a UE with which it shares no security context" noOtherAlgorithmWithoutAContextCases

def kamfIsMadeByEachSideCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["generates KAMF independently in an implementation defined way", "populates the 5G NAS security context with this KAMF", "derives all keys as if KAMF came from a successful primary authentication", "treats the 5G security context as if its KAMF were a normal one"] }]

/-- The UE and the AMF each make a KAMF in a way of their own, put it in the 5G NAS security context to be activated, and use it in all that follows as they would one that comes from an authentication. -/
abbrev kamfIsMadeByEachSide : Rule (SecurityStep "needs a KAMF without a successful primary authentication, for an emergency session") where
  sources := [⟨"33.501", "10.2.2.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase kamfIsMadeByEachSideCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "generates KAMF independently in an implementation defined way", done := true }
  broken := { roles := ["UE"], deed := "generates KAMF independently in an implementation defined way", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kamfIsMadeByEachSide.watch : Watch kamfIsMadeByEachSide where read := onOccasion "needs a KAMF without a successful primary authentication, for an emergency session" kamfIsMadeByEachSideCases

def handoverWithoutSubscriptionCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the UE has a valid 5G subscription"], deeds := ["considers the UE unauthenticated"] }]

/-- The AMF considers a UE without a valid 5G subscription as not authenticated. -/
abbrev handoverWithoutSubscription : Rule (SecurityStep "receives by handover from another RAT a UE with an active emergency session") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handoverWithoutSubscriptionCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE has a valid 5G subscription", false)], deed := "considers the UE unauthenticated", done := true }
  broken := { roles := ["AMF"], facts := [("the UE has a valid 5G subscription", false)], deed := "considers the UE unauthenticated", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverWithoutSubscription.watch : Watch handoverWithoutSubscription where read := onOccasion "receives by handover from another RAT a UE with an active emergency session" handoverWithoutSubscriptionCases

def nullIntegrityAfterTheHandoverCases : List SecurityCase :=
  [{ who := ["AMF", "gNB"], so := ["the target network policy allows unauthenticated emergency sessions"], no := ["the UE has a valid 5G subscription"], deeds := ["uses NIA0 after the handover"] }]

/-- If the policy of the target network allows such sessions, NIA0 is used in 5G after the handover. -/
abbrev nullIntegrityAfterTheHandover : Rule (SecurityStep "receives by handover from another RAT a UE with an active emergency session") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["AMF", "gNB"]
  applies x := x.inCase nullIntegrityAfterTheHandoverCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the target network policy allows unauthenticated emergency sessions", true), ("the UE has a valid 5G subscription", false)], deed := "uses NIA0 after the handover", done := true }
  broken := { roles := ["AMF"], facts := [("the target network policy allows unauthenticated emergency sessions", true), ("the UE has a valid 5G subscription", false)], deed := "uses NIA0 after the handover", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullIntegrityAfterTheHandover.watch : Watch nullIntegrityAfterTheHandover where read := onOccasion "receives by handover from another RAT a UE with an active emergency session" nullIntegrityAfterTheHandoverCases

def sessionStaysUnauthenticatedElsewhereCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["has the session continue as unauthenticated in the other RAT"] }]

/-- The session is still one without authentication in the other RAT. -/
abbrev sessionStaysUnauthenticatedElsewhere : Rule (SecurityStep "hands an unauthenticated emergency session over from 5G to another RAT") where
  sources := [⟨"33.501", "10.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sessionStaysUnauthenticatedElsewhereCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "has the session continue as unauthenticated in the other RAT", done := true }
  broken := { roles := ["AMF"], deed := "has the session continue as unauthenticated in the other RAT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStaysUnauthenticatedElsewhere.watch : Watch sessionStaysUnauthenticatedElsewhere where read := onOccasion "hands an unauthenticated emergency session over from 5G to another RAT" sessionStaysUnauthenticatedElsewhereCases

def handoverKeysAreAsUsualCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], deeds := ["derives the keys as in a normal handover"] },
   { who := ["gNB"], deeds := ["transfers the keys as in a normal handover"] }]

/-- The UE and the gNB derive and transfer the keys as in any handover, though these keys change nothing in what the NULL algorithms give. -/
abbrev handoverKeysAreAsUsual : Rule (SecurityStep "makes an Xn or N2 handover in an unauthenticated emergency session") where
  sources := [⟨"33.501", "10.2.2.3.2"⟩]
  strength := .must
  actors := ["UE", "gNB"]
  applies x := x.inCase handoverKeysAreAsUsualCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives the keys as in a normal handover", done := true }
  broken := { roles := ["UE"], deed := "derives the keys as in a normal handover", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverKeysAreAsUsual.watch : Watch handoverKeysAreAsUsual where read := onOccasion "makes an Xn or N2 handover in an unauthenticated emergency session" handoverKeysAreAsUsualCases

def sourceForwardsNullCapabilitiesCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it is the source gNB"], deeds := ["forwards to the target gNB the UE 5G security capability with NIA0 and NEA0"] }]

/-- The capabilities of the UE that the source gNB forwards to the target gNB hold NIA0 and NEA0. -/
abbrev sourceForwardsNullCapabilities : Rule (SecurityStep "makes an Xn or N2 handover in an unauthenticated emergency session") where
  sources := [⟨"33.501", "10.2.2.3.2"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase sourceForwardsNullCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it is the source gNB", true)], deed := "forwards to the target gNB the UE 5G security capability with NIA0 and NEA0", done := true }
  broken := { roles := ["gNB"], facts := [("it is the source gNB", true)], deed := "forwards to the target gNB the UE 5G security capability with NIA0 and NEA0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceForwardsNullCapabilities.watch : Watch sourceForwardsNullCapabilities where read := onOccasion "makes an Xn or N2 handover in an unauthenticated emergency session" sourceForwardsNullCapabilitiesCases

def targetSelectsNullCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it is the target gNB"], deeds := ["selects NIA0 for integrity protection and NEA0 for confidentiality"] }]

/-- The target gNB can select only these two. -/
abbrev targetSelectsNull : Rule (SecurityStep "makes an Xn or N2 handover in an unauthenticated emergency session") where
  sources := [⟨"33.501", "10.2.2.3.2"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase targetSelectsNullCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it is the target gNB", true)], deed := "selects NIA0 for integrity protection and NEA0 for confidentiality", done := true }
  broken := { roles := ["gNB"], facts := [("it is the target gNB", true)], deed := "selects NIA0 for integrity protection and NEA0 for confidentiality", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetSelectsNull.watch : Watch targetSelectsNull where read := onOccasion "makes an Xn or N2 handover in an unauthenticated emergency session" targetSelectsNullCases

def targetSelectsNothingElseCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it is the target gNB"], deeds := ["selects another AS algorithm than NIA0 and NEA0"] }]

/-- Any other choice is excluded. -/
abbrev targetSelectsNothingElse : Rule (SecurityStep "makes an Xn or N2 handover in an unauthenticated emergency session") where
  sources := [⟨"33.501", "10.2.2.3.2"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase targetSelectsNothingElseCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("it is the target gNB", true)], deed := "selects another AS algorithm than NIA0 and NEA0", done := false }
  broken := { roles := ["gNB"], facts := [("it is the target gNB", true)], deed := "selects another AS algorithm than NIA0 and NEA0", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetSelectsNothingElse.watch : Watch targetSelectsNothingElse where read := onOccasion "makes an Xn or N2 handover in an unauthenticated emergency session" targetSelectsNothingElseCases

def algorithmsStayWithoutASelectionCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it received a selection of new AS security algorithms"], deeds := ["continues to use the algorithms of before the handover"] }]

/-- A UE that gets no new AS algorithms in such a handover goes on with those that it had. -/
abbrev algorithmsStayWithoutASelection : Rule (SecurityStep "makes an intra-gNB-CU handover in an unauthenticated emergency session") where
  sources := [⟨"33.501", "10.2.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase algorithmsStayWithoutASelectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it received a selection of new AS security algorithms", false)], deed := "continues to use the algorithms of before the handover", done := true }
  broken := { roles := ["UE"], facts := [("it received a selection of new AS security algorithms", false)], deed := "continues to use the algorithms of before the handover", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmsStayWithoutASelection.watch : Watch algorithmsStayWithoutASelection where read := onOccasion "makes an intra-gNB-CU handover in an unauthenticated emergency session" algorithmsStayWithoutASelectionCases

end FiveG.Security
