import FiveG.Security.Events

/-! What 33.501 asks of the functions of the core: AMF and SEAF (5.5, 5.6), UDM, ARPF and SIDF (5.8), AUSF (5.8a), UDR (5.8b), the service-based architecture with NRF, NEF and SCP (5.9.1, 5.9.2), and NSSAAF (5.13).
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## AMF, SEAF, UDM, AUSF and UDR (33.501 5.5 to 5.8b) -/

def amfSupportsNasProtectionCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["supports ciphering of NAS signalling", "supports integrity protection of NAS signalling", "supports replay protection of NAS signalling"] }]

/-- The AMF supports ciphering, integrity protection and replay protection of NAS signalling. -/
abbrev amfSupportsNasProtection : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.5.1"⟩, ⟨"33.501", "5.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfSupportsNasProtectionCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "supports ciphering of NAS signalling", done := true }
  broken := { roles := ["AMF"], deed := "supports ciphering of NAS signalling", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSupportsNasProtection.watch : Watch amfSupportsNasProtection where read := onOccasion "declares what it supports" amfSupportsNasProtectionCases

def amfSupportsPrivacyCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["supports to trigger primary authentication with the SUCI", "supports the assignment of a 5G-GUTI", "supports the reallocation of a 5G-GUTI", "supports the confirmation of the SUPI by the UE and by the home network"] }]

/-- The AMF can trigger primary authentication with the SUCI, give a 5G-GUTI to the UE and give it another one later, and have the SUPI confirmed by the UE and by the home network. -/
abbrev amfSupportsPrivacy : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.5.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfSupportsPrivacyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "supports to trigger primary authentication with the SUCI", done := true }
  broken := { roles := ["AMF"], deed := "supports to trigger primary authentication with the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSupportsPrivacy.watch : Watch amfSupportsPrivacy where read := onOccasion "declares what it supports" amfSupportsPrivacyCases

def serviceIsDeniedWithoutSupiConfirmationCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the confirmation succeeds"], deeds := ["denies service to the UE"] }]

/-- When the SUPI is not confirmed, the AMF denies service to the UE. -/
abbrev serviceIsDeniedWithoutSupiConfirmation : Rule (SecurityStep "has the SUPI confirmed by the UE and by the home network") where
  sources := [⟨"33.501", "5.5.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase serviceIsDeniedWithoutSupiConfirmationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the confirmation succeeds", false)], deed := "denies service to the UE", done := true }
  broken := { roles := ["AMF"], facts := [("the confirmation succeeds", false)], deed := "denies service to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceIsDeniedWithoutSupiConfirmation.watch : Watch serviceIsDeniedWithoutSupiConfirmation where read := onOccasion "has the SUPI confirmed by the UE and by the home network" serviceIsDeniedWithoutSupiConfirmationCases

def seafSupportsSuciCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["supports primary authentication with the SUCI"] }]

/-- The SEAF can run primary authentication with a SUCI. -/
abbrev seafSupportsSuci : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.6"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafSupportsSuciCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "supports primary authentication with the SUCI", done := true }
  broken := { roles := ["SEAF"], deed := "supports primary authentication with the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafSupportsSuci.watch : Watch seafSupportsSuci where read := onOccasion "declares what it supports" seafSupportsSuciCases

def longTermKeysAreProtectedCases : List SecurityCase :=
  [{ who := ["UDM", "ARPF"], deeds := ["protects the long-term keys from physical attacks"] }]

/-- The long-term keys for authentication and for security associations are protected from physical attacks. -/
abbrev longTermKeysAreProtected : Rule (SecurityStep "holds the long-term keys of the subscribers") where
  sources := [⟨"33.501", "5.8.1"⟩]
  strength := .must
  actors := ["UDM", "ARPF"]
  applies x := x.inCase longTermKeysAreProtectedCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "protects the long-term keys from physical attacks", done := true }
  broken := { roles := ["UDM"], deed := "protects the long-term keys from physical attacks", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longTermKeysAreProtected.watch : Watch longTermKeysAreProtected where read := onOccasion "holds the long-term keys of the subscribers" longTermKeysAreProtectedCases

def longTermKeysDoNotLeaveCases : List SecurityCase :=
  [{ who := ["UDM", "ARPF"], deeds := ["lets a long-term key leave its secure environment unprotected"] }]

/-- No long-term key leaves the secure environment of the UDM/ARPF without protection. -/
abbrev longTermKeysDoNotLeave : Rule (SecurityStep "holds the long-term keys of the subscribers") where
  sources := [⟨"33.501", "5.8.1"⟩]
  strength := .must
  actors := ["UDM", "ARPF"]
  applies x := x.inCase longTermKeysDoNotLeaveCases
  demands x := x.done = false
  respected := { roles := ["UDM"], deed := "lets a long-term key leave its secure environment unprotected", done := false }
  broken := { roles := ["UDM"], deed := "lets a long-term key leave its secure environment unprotected", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longTermKeysDoNotLeave.watch : Watch longTermKeysDoNotLeave where read := onOccasion "holds the long-term keys of the subscribers" longTermKeysDoNotLeaveCases

def sidfIsInTheUdmCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["offers the SIDF"] }]

/-- The SIDF is a service that the UDM offers. -/
abbrev sidfIsInTheUdm : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.8.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase sidfIsInTheUdmCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "offers the SIDF", done := true }
  broken := { roles := ["UDM"], deed := "offers the SIDF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidfIsInTheUdm.watch : Watch sidfIsInTheUdm where read := onOccasion "declares what it supports" sidfIsInTheUdmCases

def sidfResolvesTheSupiCases : List SecurityCase :=
  [{ who := ["SIDF"], deeds := ["resolves the SUPI with the protection scheme that made the SUCI"] }]

/-- The SIDF finds the SUPI in the SUCI with the protection scheme that made the SUCI. -/
abbrev sidfResolvesTheSupi : Rule (SecurityStep "receives a SUCI to de-conceal") where
  sources := [⟨"33.501", "5.8.2"⟩]
  strength := .must
  actors := ["SIDF", "UDM"]
  applies x := x.inCase sidfResolvesTheSupiCases
  demands x := x.done = true
  respected := { roles := ["SIDF"], deed := "resolves the SUPI with the protection scheme that made the SUCI", done := true }
  broken := { roles := ["SIDF"], deed := "resolves the SUPI with the protection scheme that made the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidfResolvesTheSupi.watch : Watch sidfResolvesTheSupi where read := onOccasion "receives a SUCI to de-conceal" sidfResolvesTheSupiCases

def homeNetworkKeysAreHeldCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["protects the Home Network Private Key from physical attacks", "holds the Home Network Public Key Identifier of each pair"] }]

/-- The UDM holds the identifier of each key pair that serves subscriber privacy, and protects the private key from physical attacks. -/
abbrev homeNetworkKeysAreHeld : Rule (SecurityStep "holds the key pairs of the home network") where
  sources := [⟨"33.501", "5.8.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase homeNetworkKeysAreHeldCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "protects the Home Network Private Key from physical attacks", done := true }
  broken := { roles := ["UDM"], deed := "protects the Home Network Private Key from physical attacks", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeNetworkKeysAreHeld.watch : Watch homeNetworkKeysAreHeld where read := onOccasion "holds the key pairs of the home network" homeNetworkKeysAreHeldCases

def privacyAlgorithmRunsSafelyCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["runs it in its secure environment"] }]

/-- The UDM runs the algorithm of subscriber privacy in its secure environment. -/
abbrev privacyAlgorithmRunsSafely : Rule (SecurityStep "runs the algorithm of subscriber privacy") where
  sources := [⟨"33.501", "5.8.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase privacyAlgorithmRunsSafelyCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "runs it in its secure environment", done := true }
  broken := { roles := ["UDM"], deed := "runs it in its secure environment", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def privacyAlgorithmRunsSafely.watch : Watch privacyAlgorithmRunsSafely where read := onOccasion "runs the algorithm of subscriber privacy" privacyAlgorithmRunsSafelyCases

def ausfHandlesBothAccessesCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["handles authentication for 3GPP access", "handles authentication for non-3GPP access"] }]

/-- The AUSF handles authentication requests for 3GPP access and for non-3GPP access. -/
abbrev ausfHandlesBothAccesses : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.8a"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfHandlesBothAccessesCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "handles authentication for 3GPP access", done := true }
  broken := { roles := ["AUSF"], deed := "handles authentication for 3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfHandlesBothAccesses.watch : Watch ausfHandlesBothAccesses where read := onOccasion "declares what it supports" ausfHandlesBothAccessesCases

def supiWaitsForConfirmationCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the VPLMN asked for the authentication with a SUCI"], no := ["the authentication is confirmed"], deeds := ["gives the SUPI"] }]

/-- When the VPLMN asked with a SUCI, the AUSF does not give it the SUPI before the authentication is confirmed. -/
abbrev supiWaitsForConfirmation : Rule (SecurityStep "answers a VPLMN during an authentication") where
  sources := [⟨"33.501", "5.8a"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase supiWaitsForConfirmationCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the VPLMN asked for the authentication with a SUCI", true), ("the authentication is confirmed", false)], deed := "gives the SUPI", done := false }
  broken := { roles := ["AUSF"], facts := [("the VPLMN asked for the authentication with a SUCI", true), ("the authentication is confirmed", false)], deed := "gives the SUPI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiWaitsForConfirmation.watch : Watch supiWaitsForConfirmation where read := onOccasion "answers a VPLMN during an authentication" supiWaitsForConfirmationCases

def supiIsGivenOnceConfirmedCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the VPLMN asked for the authentication with a SUCI", "the authentication is confirmed"], deeds := ["gives the SUPI"] }]

/-- Once the authentication is confirmed, the AUSF gives the SUPI to the VPLMN that had asked with a SUCI. -/
abbrev supiIsGivenOnceConfirmed : Rule (SecurityStep "answers a VPLMN during an authentication") where
  sources := [⟨"33.501", "5.8a"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase supiIsGivenOnceConfirmedCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the VPLMN asked for the authentication with a SUCI", true), ("the authentication is confirmed", true)], deed := "gives the SUPI", done := true }
  broken := { roles := ["AUSF"], facts := [("the VPLMN asked for the authentication with a SUCI", true), ("the authentication is confirmed", true)], deed := "gives the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiIsGivenOnceConfirmed.watch : Watch supiIsGivenOnceConfirmed where read := onOccasion "answers a VPLMN during an authentication" supiIsGivenOnceConfirmedCases

def udmLearnsEachResultCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["informs the UDM of the result"] }]

/-- The AUSF tells the UDM that an authentication of a subscriber took place, whether it succeeded or not. -/
abbrev udmLearnsEachResult : Rule (SecurityStep "ends the authentication of a subscriber") where
  sources := [⟨"33.501", "5.8a"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase udmLearnsEachResultCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "informs the UDM of the result", done := true }
  broken := { roles := ["AUSF"], deed := "informs the UDM of the result", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmLearnsEachResult.watch : Watch udmLearnsEachResult where read := onOccasion "ends the authentication of a subscriber" udmLearnsEachResultCases

def authenticationDataIsGuardedCases : List SecurityCase :=
  [{ who := ["UDR"], no := ["the access is authorised", "the UDR is one with the UDM"], deeds := ["gives access to the data"] }]

/-- The UDR, when it is apart from the UDM, prevents any access to the authentication data of a UE that is not authorised. -/
abbrev authenticationDataIsGuarded : Rule (SecurityStep "is asked for the authentication data of a UE") where
  sources := [⟨"33.501", "5.8b"⟩]
  strength := .must
  actors := ["UDR"]
  applies x := x.inCase authenticationDataIsGuardedCases
  demands x := x.done = false
  respected := { roles := ["UDR"], facts := [("the access is authorised", false), ("the UDR is one with the UDM", false)], deed := "gives access to the data", done := false }
  broken := { roles := ["UDR"], facts := [("the access is authorised", false), ("the UDR is one with the UDM", false)], deed := "gives access to the data", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationDataIsGuarded.watch : Watch authenticationDataIsGuarded where read := onOccasion "is asked for the authentication data of a UE" authenticationDataIsGuardedCases

def onlyTheUdmUpdatesSecurityDataCases : List SecurityCase :=
  [{ who := ["UDR"], no := ["the UDM asks for it", "the UDR is one with the UDM"], deeds := ["updates the information"] }]

/-- Nobody but the UDM can update security information in a UDR that is apart from it, such as the SQN after a resynchronisation. -/
abbrev onlyTheUdmUpdatesSecurityData : Rule (SecurityStep "is asked to update security information") where
  sources := [⟨"33.501", "5.8b"⟩]
  strength := .must
  actors := ["UDR"]
  applies x := x.inCase onlyTheUdmUpdatesSecurityDataCases
  demands x := x.done = false
  respected := { roles := ["UDR"], facts := [("the UDM asks for it", false), ("the UDR is one with the UDM", false)], deed := "updates the information", done := false }
  broken := { roles := ["UDR"], facts := [("the UDM asks for it", false), ("the UDR is one with the UDM", false)], deed := "updates the information", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheUdmUpdatesSecurityData.watch : Watch onlyTheUdmUpdatesSecurityData where read := onOccasion "is asked to update security information" onlyTheUdmUpdatesSecurityDataCases

/-! ## the service-based architecture (33.501 5.9.1, 5.9.2, 5.13) -/

def trustBoundariesAreProtectedCases : List SecurityCase :=
  [{ who := ["NF", "SCP", "SEPP"], no := ["NDS/IP protects the message from end to end"], deeds := ["meets the requirements of 33.501 5.9.2 to 5.9.4"] }]

/-- A message that goes from one trust zone to another, so between two operators in each case, meets the requirements of 5.9.2 to 5.9.4, unless NDS/IP protects it from end to end. -/
abbrev trustBoundariesAreProtected : Rule (SecurityStep "sends a message over a trust boundary") where
  sources := [⟨"33.501", "5.9.1"⟩]
  strength := .must
  actors := ["NF", "SCP", "SEPP"]
  applies x := x.inCase trustBoundariesAreProtectedCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("NDS/IP protects the message from end to end", false)], deed := "meets the requirements of 33.501 5.9.2 to 5.9.4", done := true }
  broken := { roles := ["NF"], facts := [("NDS/IP protects the message from end to end", false)], deed := "meets the requirements of 33.501 5.9.2 to 5.9.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trustBoundariesAreProtected.watch : Watch trustBoundariesAreProtected where read := onOccasion "sends a message over a trust boundary" trustBoundariesAreProtectedCases

def discoveryIsProtectedCases : List SecurityCase :=
  [{ who := ["NRF", "NF"], deeds := ["supports confidentiality of discovery and registration", "supports integrity protection of discovery and registration", "supports replay protection of discovery and registration"] }]

/-- Registration and discovery of NF services support confidentiality, integrity and replay protection, at the NRF as at the NF that uses it. -/
abbrev discoveryIsProtected : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.2.1"⟩]
  strength := .must
  actors := ["NRF", "NF"]
  applies x := x.inCase discoveryIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "supports confidentiality of discovery and registration", done := true }
  broken := { roles := ["NRF"], deed := "supports confidentiality of discovery and registration", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryIsProtected.watch : Watch discoveryIsProtected where read := onOccasion "declares what it supports" discoveryIsProtectedCases

def nrfControlsItsRequestsCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["can make sure that discovery and registration requests are authorised", "can hide the topology of its NFs from another domain"] }]

/-- The NRF can make sure that a request for discovery or registration is authorised, and hide from another domain which NFs are there and which are available. -/
abbrev nrfControlsItsRequests : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfControlsItsRequestsCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "can make sure that discovery and registration requests are authorised", done := true }
  broken := { roles := ["NRF"], deed := "can make sure that discovery and registration requests are authorised", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfControlsItsRequests.watch : Watch nrfControlsItsRequests where read := onOccasion "declares what it supports" nrfControlsItsRequestsCases

def directCommunicationIsMutualCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["supports mutual authentication in direct communication with another NF"] }]

/-- Two NFs that talk directly, as consumer and producer of a service, can authenticate each other. Nothing is said of a communication through an SCP or a SEPP. -/
abbrev directCommunicationIsMutual : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.2.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase directCommunicationIsMutualCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "supports mutual authentication in direct communication with another NF", done := true }
  broken := { roles := ["NF"], deed := "supports mutual authentication in direct communication with another NF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directCommunicationIsMutual.watch : Watch directCommunicationIsMutual where read := onOccasion "declares what it supports" directCommunicationIsMutualCases

def nfValidatesMessagesCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["validates the message"] }]

/-- Each NF checks every message that comes in. -/
abbrev nfValidatesMessages : Rule (SecurityStep "receives a message") where
  sources := [⟨"33.501", "5.9.2.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase nfValidatesMessagesCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "validates the message", done := true }
  broken := { roles := ["NF"], deed := "validates the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfValidatesMessages.watch : Watch nfValidatesMessages where read := onOccasion "receives a message" nfValidatesMessagesCases

def invalidMessageIsRefusedCases : List SecurityCase :=
  [{ who := ["NF"], no := ["the message is valid"], deeds := ["rejects or discards the message"] }]

/-- A message that breaks the protocol or does not fit the state of the network is rejected, or discarded. -/
abbrev invalidMessageIsRefused : Rule (SecurityStep "receives a message") where
  sources := [⟨"33.501", "5.9.2.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase invalidMessageIsRefusedCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the message is valid", false)], deed := "rejects or discards the message", done := true }
  broken := { roles := ["NF"], facts := [("the message is valid", false)], deed := "rejects or discards the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidMessageIsRefused.watch : Watch invalidMessageIsRefused where read := onOccasion "receives a message" invalidMessageIsRefusedCases

def nrfIsTheAuthorisationServerCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["acts as authorisation server", "provides access tokens", "maintains the NF profiles"] }]

/-- The NRF is the authorisation server of the core: it answers discovery, keeps the NF profiles and provides the access tokens. -/
abbrev nrfIsTheAuthorisationServer : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfIsTheAuthorisationServerCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "acts as authorisation server", done := true }
  broken := { roles := ["NRF"], deed := "acts as authorisation server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfIsTheAuthorisationServer.watch : Watch nrfIsTheAuthorisationServer where read := onOccasion "declares what it supports" nrfIsTheAuthorisationServerCases

def nrfAnswersDiscoveryCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["gives the instances that it found to the one that asked"] }]

/-- The NRF gives what it found, the NF instances or their service instances, to the NF instance or the SCP that asked. -/
abbrev nrfAnswersDiscovery : Rule (SecurityStep "receives an authorised discovery request") where
  sources := [⟨"33.501", "5.9.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfAnswersDiscoveryCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "gives the instances that it found to the one that asked", done := true }
  broken := { roles := ["NRF"], deed := "gives the instances that it found to the one that asked", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfAnswersDiscovery.watch : Watch nrfAnswersDiscovery where read := onOccasion "receives an authorised discovery request" nrfAnswersDiscoveryCases

def nrfAndNfAuthenticateEachOtherCases : List SecurityCase :=
  [{ who := ["NRF", "NF"], deeds := ["authenticates the other side"] }]

/-- The NRF and the NF that asks for a service authenticate each other. -/
abbrev nrfAndNfAuthenticateEachOther : Rule (SecurityStep "takes part in a service request of an NF to the NRF") where
  sources := [⟨"33.501", "5.9.2.2"⟩]
  strength := .must
  actors := ["NRF", "NF"]
  applies x := x.inCase nrfAndNfAuthenticateEachOtherCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "authenticates the other side", done := true }
  broken := { roles := ["NRF"], deed := "authenticates the other side", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfAndNfAuthenticateEachOther.watch : Watch nrfAndNfAuthenticateEachOther where read := onOccasion "takes part in a service request of an NF to the NRF" nrfAndNfAuthenticateEachOtherCases

def nrfMayHelpNfsCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["provides authentication and authorisation for the communication between NFs"] }]

/-- The NRF may provide NFs with the authentication and the authorisation that they need for a secure communication with each other. -/
abbrev nrfMayHelpNfs : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.inCase nrfMayHelpNfsCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "provides authentication and authorisation for the communication between NFs", done := true }
  broken := { roles := ["NRF"], deed := "provides authentication and authorisation for the communication between NFs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfMayHelpNfs.watch : Watch nrfMayHelpNfs where read := onOccasion "declares what it supports" nrfMayHelpNfsCases

def nefProtectsItsInterfaceCases : List SecurityCase :=
  [{ who := ["NEF"], deeds := ["supports integrity protection with an Application Function", "supports replay protection with an Application Function", "supports confidentiality protection with an Application Function", "supports mutual authentication with an Application Function", "can determine whether an Application Function is authorised"] }]

/-- Between the NEF and an Application Function, integrity, replay and confidentiality protection and mutual authentication are supported, and the NEF can tell whether this function is authorised to deal with the NFs in question. -/
abbrev nefProtectsItsInterface : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.2.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefProtectsItsInterfaceCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "supports integrity protection with an Application Function", done := true }
  broken := { roles := ["NEF"], deed := "supports integrity protection with an Application Function", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefProtectsItsInterface.watch : Watch nefProtectsItsInterface where read := onOccasion "declares what it supports" nefProtectsItsInterfaceCases

def nefKeepsInternalInformationCases : List SecurityCase :=
  [{ who := ["NEF"], deeds := ["gives internal information of the 5G core", "gives a SUPI"] }]

/-- The NEF lets no internal information of the core, such as a DNN or an S-NSSAI, leave the domain of the 3GPP operator, and no SUPI. -/
abbrev nefKeepsInternalInformation : Rule (SecurityStep "sends data out of the domain of the operator") where
  sources := [⟨"33.501", "5.9.2.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefKeepsInternalInformationCases
  demands x := x.done = false
  respected := { roles := ["NEF"], deed := "gives internal information of the 5G core", done := false }
  broken := { roles := ["NEF"], deed := "gives internal information of the 5G core", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefKeepsInternalInformation.watch : Watch nefKeepsInternalInformation where read := onOccasion "sends data out of the domain of the operator" nefKeepsInternalInformationCases

def scpIsAuthenticatedCases : List SecurityCase :=
  [{ who := ["SCP", "NF"], no := ["the endpoint of the SCP stands in the NF"], deeds := ["authenticates the other side"] }]

/-- An SCP and an NF authenticate each other, and so do two SCPs of one PLMN or SNPN. An endpoint of the SCP that stands in the NF is apart. -/
abbrev scpIsAuthenticated : Rule (SecurityStep "communicates as or with an SCP") where
  sources := [⟨"33.501", "5.9.2.4"⟩]
  strength := .must
  actors := ["SCP", "NF"]
  applies x := x.inCase scpIsAuthenticatedCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("the endpoint of the SCP stands in the NF", false)], deed := "authenticates the other side", done := true }
  broken := { roles := ["SCP"], facts := [("the endpoint of the SCP stands in the NF", false)], deed := "authenticates the other side", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpIsAuthenticated.watch : Watch scpIsAuthenticated where read := onOccasion "communicates as or with an SCP" scpIsAuthenticatedCases

def scpTrafficIsProtectedCases : List SecurityCase :=
  [{ who := ["SCP", "NF"], no := ["the endpoint of the SCP stands in the NF"], deeds := ["protects the confidentiality of the exchange", "protects the integrity of the exchange", "protects the exchange against replay"] }]

/-- All that an SCP exchanges with an NF or with another SCP is protected in confidentiality, in integrity and against replay. An endpoint of the SCP that stands in the NF is apart. -/
abbrev scpTrafficIsProtected : Rule (SecurityStep "communicates as or with an SCP") where
  sources := [⟨"33.501", "5.9.2.4"⟩]
  strength := .must
  actors := ["SCP", "NF"]
  applies x := x.inCase scpTrafficIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("the endpoint of the SCP stands in the NF", false)], deed := "protects the confidentiality of the exchange", done := true }
  broken := { roles := ["SCP"], facts := [("the endpoint of the SCP stands in the NF", false)], deed := "protects the confidentiality of the exchange", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpTrafficIsProtected.watch : Watch scpTrafficIsProtected where read := onOccasion "communicates as or with an SCP" scpTrafficIsProtectedCases

def colocationMaySufficeCases : List SecurityCase :=
  [{ who := ["SCP", "NF"], so := ["the endpoint of the SCP stands in the NF"], deeds := ["relies on the co-location for authentication and protection"] }]

/-- When the endpoint of the SCP stands in the NF, this alone may meet the need for authentication and protection. -/
abbrev colocationMaySuffice : Rule (SecurityStep "communicates as or with an SCP") where
  sources := [⟨"33.501", "5.9.2.4"⟩]
  strength := .may
  actors := ["SCP", "NF"]
  applies x := x.inCase colocationMaySufficeCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("the endpoint of the SCP stands in the NF", true)], deed := "relies on the co-location for authentication and protection", done := true }
  broken := { roles := ["SCP"], facts := [("the endpoint of the SCP stands in the NF", true)], deed := "relies on the co-location for authentication and protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def colocationMaySuffice.watch : Watch colocationMaySuffice where read := onOccasion "communicates as or with an SCP" colocationMaySufficeCases

def colocationOnlyWhenItHoldsCases : List SecurityCase :=
  [{ who := ["SCP", "NF"], no := ["the endpoint of the SCP stands in the NF"], deeds := ["relies on the co-location for authentication and protection"] }]

/-- Elsewhere, nothing stands in for authentication and protection. -/
abbrev colocationOnlyWhenItHolds : Rule (SecurityStep "communicates as or with an SCP") where
  sources := [⟨"33.501", "5.9.2.4"⟩]
  strength := .must
  actors := ["SCP", "NF"]
  applies x := x.inCase colocationOnlyWhenItHoldsCases
  demands x := x.done = false
  respected := { roles := ["SCP"], facts := [("the endpoint of the SCP stands in the NF", false)], deed := "relies on the co-location for authentication and protection", done := false }
  broken := { roles := ["SCP"], facts := [("the endpoint of the SCP stands in the NF", false)], deed := "relies on the co-location for authentication and protection", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def colocationOnlyWhenItHolds.watch : Watch colocationOnlyWhenItHolds where read := onOccasion "communicates as or with an SCP" colocationOnlyWhenItHoldsCases

def scpProtectsItsInsideCases : List SecurityCase :=
  [{ who := ["SCP"], deeds := ["protects the confidentiality of the exchange", "protects the integrity of the exchange", "protects the exchange against replay"] }]

/-- On its internal interfaces too, the SCP gives confidentiality, integrity and replay protection. -/
abbrev scpProtectsItsInside : Rule (SecurityStep "communicates between its own parts") where
  sources := [⟨"33.501", "5.9.2.4"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.inCase scpProtectsItsInsideCases
  demands x := x.done = true
  respected := { roles := ["SCP"], deed := "protects the confidentiality of the exchange", done := true }
  broken := { roles := ["SCP"], deed := "protects the confidentiality of the exchange", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpProtectsItsInside.watch : Watch scpProtectsItsInside where read := onOccasion "communicates between its own parts" scpProtectsItsInsideCases

def scpAddsTheNetworkIdCases : List SecurityCase :=
  [{ who := ["SCP"], so := ["the SCP can determine the PLMN ID or SNPN ID"], no := ["the message has the 3gpp-Sbi-Originating-Network-Id header"], deeds := ["adds the 3gpp-Sbi-Originating-Network-Id header"] }]

/-- When the NF left out the 3gpp-Sbi-Originating-Network-Id header and the SCP can tell which PLMN ID or SNPN ID belongs there, the SCP should add it. -/
abbrev scpAddsTheNetworkId : Rule (SecurityStep "forwards a request or a notification of an NF") where
  sources := [⟨"33.501", "5.9.2.4"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.inCase scpAddsTheNetworkIdCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("the SCP can determine the PLMN ID or SNPN ID", true), ("the message has the 3gpp-Sbi-Originating-Network-Id header", false)], deed := "adds the 3gpp-Sbi-Originating-Network-Id header", done := true }
  broken := { roles := ["SCP"], facts := [("the SCP can determine the PLMN ID or SNPN ID", true), ("the message has the 3gpp-Sbi-Originating-Network-Id header", false)], deed := "adds the 3gpp-Sbi-Originating-Network-Id header", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpAddsTheNetworkId.watch : Watch scpAddsTheNetworkId where read := onOccasion "forwards a request or a notification of an NF" scpAddsTheNetworkIdCases

def nssaafSupportsCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["supports access to an SNPN with the credentials of an AAA server", "supports slice-specific re-authentication and re-authorisation triggered by the AAA-S", "supports slice-specific revocation triggered by the AAA-S"] }]

/-- The NSSAAF supports access to an SNPN with credentials of a Credentials Holder that uses an AAA server (I.2.2.2), and the re-authentication, re-authorisation and revocation of a slice that the AAA-S triggers. -/
abbrev nssaafSupports : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.13"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafSupportsCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "supports access to an SNPN with the credentials of an AAA server", done := true }
  broken := { roles := ["NSSAAF"], deed := "supports access to an SNPN with the credentials of an AAA server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafSupports.watch : Watch nssaafSupports where read := onOccasion "declares what it supports" nssaafSupportsCases

def nssaafHandlesSliceAuthenticationCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["applies the procedure of 33.501 16", "sends the request to the AAA-S concerned"] }]

/-- The NSSAAF handles the request as clause 16 says, and sends it to the AAA-S that it is for. -/
abbrev nssaafHandlesSliceAuthentication : Rule (SecurityStep "receives a slice-specific authentication request from the serving AMF") where
  sources := [⟨"33.501", "5.13"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafHandlesSliceAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "applies the procedure of 33.501 16", done := true }
  broken := { roles := ["NSSAAF"], deed := "applies the procedure of 33.501 16", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafHandlesSliceAuthentication.watch : Watch nssaafHandlesSliceAuthentication where read := onOccasion "receives a slice-specific authentication request from the serving AMF" nssaafHandlesSliceAuthenticationCases

def nssaafTranslatesCases : List SecurityCase :=
  [{ who := ["NSSAAF"], so := ["the message comes from the AMF or the AUSF"], no := ["the message comes from the AAA server"], deeds := ["translates it into the AAA protocol"] },
   { who := ["NSSAAF"], so := ["the message comes from the AAA server"], no := ["the message comes from the AMF or the AUSF"], deeds := ["translates it into a service-based message"] }]

/-- The NSSAAF turns a service-based message of the AMF or of the AUSF into the AAA protocol of the AAA-P or AAA-S, and any AAA protocol into a service-based message. -/
abbrev nssaafTranslates : Rule (SecurityStep "passes a message between the core and an AAA server") where
  sources := [⟨"33.501", "5.13"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafTranslatesCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], facts := [("the message comes from the AMF or the AUSF", true), ("the message comes from the AAA server", false)], deed := "translates it into the AAA protocol", done := true }
  broken := { roles := ["NSSAAF"], facts := [("the message comes from the AMF or the AUSF", true), ("the message comes from the AAA server", false)], deed := "translates it into the AAA protocol", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafTranslates.watch : Watch nssaafTranslates where read := onOccasion "passes a message between the core and an AAA server" nssaafTranslatesCases

end FiveG.Security
