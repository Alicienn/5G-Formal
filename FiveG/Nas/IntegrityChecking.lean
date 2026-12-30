import FiveG.Nas.CommonReading

/-! Integrity protection of NAS signalling messages (24.501 4.4.4): when 5G-IA0 may be used, how the MAC is made, which messages the UE and the AMF process before and after the secure exchange of NAS messages, and what the AMF does with a request that fails the integrity check. -/
namespace FiveG.Nas

/-! ## Integrity protection -/

def nullIntegrityOnlyForCases : List StepCase :=
  [([], [unauthenticatedEmergency, actsForFnRg, actsForN5gc, actsForAun3], [selectsNullIntegrity])]
/-- The AMF puts 5G-IA0 in the current context only for an unauthenticated UE allowed to establish emergency services, a W-AGF acting on behalf of an FN-RG or of an N5GC device, or a 5G-RG acting on behalf of an AUN3 device. -/
abbrev nullIntegrityOnlyFor : Rule (Step choosesAlgorithms) where
  sources := [⟨"24.501", "4.4.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nullIntegrityOnlyForCases
  demands x := x.done = false
  respected := { facts := [(unauthenticatedEmergency, false), (actsForFnRg, false), (actsForN5gc, false), (actsForAun3, false)], deed := selectsNullIntegrity, done := false }
  broken := { facts := [(unauthenticatedEmergency, false), (actsForFnRg, false), (actsForN5gc, false), (actsForAun3, false)], deed := selectsNullIntegrity, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullIntegrityOnlyFor.watch : Watch nullIntegrityOnlyFor where read := networkSteps choosesAlgorithms

def headerWhateverAlgorithmCases : List StepCase :=
  [([usesNullIntegrity, protectedMessage], [toBeCiphered, messageIs securityCommandName, messageIs securityCompleteName], [setsHeader protectedHeader]),
   ([usesNullIntegrity, protectedMessage, toBeCiphered], [messageIs securityCommandName, messageIs securityCompleteName], [setsHeader cipheredHeader]),
   ([usesNullCiphering, protectedMessage, toBeCiphered], [messageIs securityCommandName, messageIs securityCompleteName], [setsHeader cipheredHeader])]
/-- The UE and the AMF set the security header type by the same rules whatever the algorithms: a message sent integrity protected says so, and one also ciphered says that too, with 5G-IA0 or 5G-EA0 as with any other algorithm; the security mode control messages go as their clauses say. -/
abbrev headerWhateverAlgorithm : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.4.1"⟩, ⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase headerWhateverAlgorithmCases
  demands x := x.done = true
  respected := { facts := [(usesNullIntegrity, true), (protectedMessage, true), (toBeCiphered, false), (messageIs securityCommandName, false), (messageIs securityCompleteName, false)], deed := setsHeader protectedHeader, done := true }
  broken := { facts := [(usesNullIntegrity, true), (protectedMessage, true), (toBeCiphered, false), (messageIs securityCommandName, false), (messageIs securityCompleteName, false)], deed := setsHeader protectedHeader, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerWhateverAlgorithm.watch : Watch headerWhateverAlgorithm where read := fun es => ueSteps sendsNasMessage .whole es ++ networkSteps sendsNasMessage .whole es

def nullCountsAsProtectionCases : List StepCase :=
  [([usesNullIntegrity, headerSaysProtected], [], [regardsAs protectedHeader]),
   ([usesNullCiphering, headerSaysCiphered], [], [regardsAs asCiphered])]
/-- With 5G-IA0 selected, the receiver regards a message whose security header says integrity protected as integrity protected; with 5G-EA0, one whose header says ciphered as ciphered. -/
abbrev nullCountsAsProtection : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.1"⟩, ⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nullCountsAsProtectionCases
  demands x := x.done = true
  respected := { facts := [(usesNullIntegrity, true), (headerSaysProtected, true)], deed := regardsAs protectedHeader, done := true }
  broken := { facts := [(usesNullIntegrity, true), (headerSaysProtected, true)], deed := regardsAs protectedHeader, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullCountsAsProtection.watch : Watch nullCountsAsProtection where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

def ciphersBeforeMacCases : List StepCase :=
  [([protectedMessage, toBeCiphered], [], [computesMac overCiphered]),
   ([protectedMessage], [toBeCiphered], [computesMac overPlain])]
/-- A message to be ciphered and integrity protected is ciphered first, and the MAC is computed over the ciphered message and the NAS sequence number; one only integrity protected has its MAC over the unciphered message and the NAS sequence number. -/
abbrev ciphersBeforeMac : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.4.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase ciphersBeforeMacCases
  demands x := x.done = true
  respected := { facts := [(protectedMessage, true), (toBeCiphered, true)], deed := computesMac overCiphered, done := true }
  broken := { facts := [(protectedMessage, true), (toBeCiphered, true)], deed := computesMac overCiphered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ciphersBeforeMac.watch : Watch ciphersBeforeMac where read := fun es => ueSteps sendsNasMessage .whole es ++ networkSteps sendsNasMessage .whole es

def noProtectionOf5gsmAloneCases : List StepCase :=
  [([carries5gsm], [], [protects5gsmAlone])]
/-- A 5GSM message is protected only through the 5GMM message that carries it: no integrity protection or ciphering of its own, and the 5GMM message has one Sequence number IE and one Message authentication code IE. -/
abbrev noProtectionOf5gsmAlone : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.1"⟩, ⟨"24.501", "4.4.4.1"⟩, ⟨"24.501", "4.4.4.2"⟩, ⟨"24.501", "4.4.4.3"⟩, ⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase noProtectionOf5gsmAloneCases
  demands x := x.done = false
  respected := { facts := [(carries5gsm, true)], deed := protects5gsmAlone, done := false }
  broken := { facts := [(carries5gsm, true)], deed := protects5gsmAlone, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noProtectionOf5gsmAlone.watch : Watch noProtectionOf5gsmAlone where read := fun es => ueSteps sendsNasMessage .whole es ++ networkSteps sendsNasMessage .whole es

/-! ## What the receiver processes -/

def ueWaitsForSecurityCases : List StepCase :=
  [([], [secureExchange, messageIs identityForSuci, messageIs authenticationRequestName, messageIs authenticationResultName, messageIs authenticationRejectName, messageIs rejectWithOtherCause, messageIs acceptNotSwitchOff, messageIs serviceRejectOtherCause], [processesMessage, forwardsTo5gsm])]
/-- Before the network has set up the secure exchange of NAS messages, the 5GMM entity of the UE neither processes nor forwards to the 5GSM entity a NAS signalling message, save an IDENTITY REQUEST for the SUCI, an AUTHENTICATION REQUEST, RESULT or REJECT, a REGISTRATION REJECT with a 5GMM cause other than 76, 78, 81 and 82, a DEREGISTRATION ACCEPT not for switch off, and a SERVICE REJECT with a 5GMM cause other than 76 and 78. -/
abbrev ueWaitsForSecurity : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueWaitsForSecurityCases
  demands x := x.done = false
  respected := { facts := [(secureExchange, false), (messageIs identityForSuci, false), (messageIs authenticationRequestName, false), (messageIs authenticationResultName, false), (messageIs authenticationRejectName, false), (messageIs rejectWithOtherCause, false), (messageIs acceptNotSwitchOff, false), (messageIs serviceRejectOtherCause, false)], deed := processesMessage, done := false }
  broken := { facts := [(secureExchange, false), (messageIs identityForSuci, false), (messageIs authenticationRequestName, false), (messageIs authenticationResultName, false), (messageIs authenticationRejectName, false), (messageIs rejectWithOtherCause, false), (messageIs acceptNotSwitchOff, false), (messageIs serviceRejectOtherCause, false)], deed := processesMessage, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueWaitsForSecurity.watch : Watch ueWaitsForSecurity where read := ueSteps getsNasMessage

def amfWaitsForSecurityCases : List StepCase :=
  [([], [secureExchange, messageIs registrationRequestName, messageIs identityResponseForSuci, messageIs authenticationResponseName, messageIs authenticationFailureName, messageIs securityRejectName, messageIs deregistrationRequestKind, messageIs deregistrationAcceptKind], [processesMessage, forwardsTo5gsm])]
/-- Before the secure exchange of NAS messages is there, the 5GMM entity of the AMF neither processes nor forwards to the 5GSM entity a NAS signalling message, save a REGISTRATION REQUEST, an IDENTITY RESPONSE for the SUCI, an AUTHENTICATION RESPONSE or FAILURE, a SECURITY MODE REJECT, and a DEREGISTRATION REQUEST or ACCEPT. -/
abbrev amfWaitsForSecurity : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfWaitsForSecurityCases
  demands x := x.done = false
  respected := { facts := [(secureExchange, false), (messageIs registrationRequestName, false), (messageIs identityResponseForSuci, false), (messageIs authenticationResponseName, false), (messageIs authenticationFailureName, false), (messageIs securityRejectName, false), (messageIs deregistrationRequestKind, false), (messageIs deregistrationAcceptKind, false)], deed := processesMessage, done := false }
  broken := { facts := [(secureExchange, false), (messageIs registrationRequestName, false), (messageIs identityResponseForSuci, false), (messageIs authenticationResponseName, false), (messageIs authenticationFailureName, false), (messageIs securityRejectName, false), (messageIs deregistrationRequestKind, false), (messageIs deregistrationAcceptKind, false)], deed := processesMessage, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfWaitsForSecurity.watch : Watch amfWaitsForSecurity where read := networkSteps getsNasMessage

def amfProcessesDespiteMacCases : List StepCase :=
  [([holdsCurrent, messageIs registrationRequestName], [secureExchange], [processesMessage]),
   ([holdsCurrent, messageIs identityResponseForSuci], [secureExchange], [processesMessage]),
   ([holdsCurrent, messageIs authenticationResponseName], [secureExchange], [processesMessage]),
   ([holdsCurrent, messageIs authenticationFailureName], [secureExchange], [processesMessage]),
   ([holdsCurrent, messageIs securityRejectName], [secureExchange], [processesMessage]),
   ([holdsCurrent, messageIs deregistrationRequestKind], [secureExchange], [processesMessage]),
   ([holdsCurrent, messageIs deregistrationAcceptKind], [secureExchange], [processesMessage]),
   ([holdsCurrent, messageIs serviceRequestName], [secureExchange], [processesMessage]),
   ([holdsCurrent, messageIs controlPlaneRequestName], [secureExchange], [processesMessage])]
/-- Once a current context exists and until the secure exchange is there, the AMF processes these messages whether their MAC passes the check or not: REGISTRATION REQUEST, IDENTITY RESPONSE for the SUCI, AUTHENTICATION RESPONSE, AUTHENTICATION FAILURE, SECURITY MODE REJECT, DEREGISTRATION REQUEST, DEREGISTRATION ACCEPT, SERVICE REQUEST and CONTROL PLANE SERVICE REQUEST. -/
abbrev amfProcessesDespiteMac : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfProcessesDespiteMacCases
  demands x := x.done = true
  respected := { facts := [(holdsCurrent, true), (messageIs registrationRequestName, true), (secureExchange, false)], deed := processesMessage, done := true }
  broken := { facts := [(holdsCurrent, true), (messageIs registrationRequestName, true), (secureExchange, false)], deed := processesMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfProcessesDespiteMac.watch : Watch amfProcessesDespiteMac where read := networkSteps getsNasMessage

def onlyCheckedOnceSecureCases : List StepCase :=
  [([secureExchange], [integrityProtected], [processesMessage])]
/-- Once the secure exchange is there, the receiving 5GMM entity of the UE or of the AMF processes only NAS signalling messages that passed the integrity check. -/
abbrev onlyCheckedOnceSecure : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.2"⟩, ⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase onlyCheckedOnceSecureCases
  demands x := x.done = false
  respected := { facts := [(secureExchange, true), (integrityProtected, false)], deed := processesMessage, done := false }
  broken := { facts := [(secureExchange, true), (integrityProtected, false)], deed := processesMessage, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyCheckedOnceSecure.watch : Watch onlyCheckedOnceSecure where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

def discardsFailedOnceSecureCases : List StepCase :=
  [([secureExchange, failsIntegrity], [messageIs securityCommandName], [discardsMessage]),
   ([secureExchange, notProtected], [], [discardsMessage])]
/-- Then the NAS of the UE or of the AMF discards a message that fails the integrity check, or that comes without integrity protection; a SECURITY MODE COMMAND that fails it is handled as 5.4.2.5 says. -/
abbrev discardsFailedOnceSecure : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.2"⟩, ⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase discardsFailedOnceSecureCases
  demands x := x.done = true
  respected := { facts := [(secureExchange, true), (failsIntegrity, true), (messageIs securityCommandName, false)], deed := discardsMessage, done := true }
  broken := { facts := [(secureExchange, true), (failsIntegrity, true), (messageIs securityCommandName, false)], deed := discardsMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsFailedOnceSecure.watch : Watch discardsFailedOnceSecure where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

def failedCommandAsInCases : List StepCase :=
  [([failsIntegrity, messageIs securityCommandName], [], [handlesAsIn "5.4.2.5"])]
/-- A SECURITY MODE COMMAND that fails the integrity check is handled as 5.4.2.5 says. -/
abbrev failedCommandAsIn : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase failedCommandAsInCases
  demands x := x.done = true
  respected := { facts := [(failsIntegrity, true), (messageIs securityCommandName, true)], deed := handlesAsIn "5.4.2.5", done := true }
  broken := { facts := [(failsIntegrity, true), (messageIs securityCommandName, true)], deed := handlesAsIn "5.4.2.5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedCommandAsIn.watch : Watch failedCommandAsIn where read := ueSteps getsNasMessage

/-! ## Requests that fail the integrity check at the AMF -/

def authenticatesFailedRegistrationCases : List StepCase :=
  [([messageIs initialRegistrationKind, failsIntegrity], [forEmergencyServices], [authenticatesFirst, runsSmc])]
/-- If a REGISTRATION REQUEST for initial registration, not for emergency services, fails the integrity check, the AMF authenticates the subscriber before going on with it, and initiates a security mode control procedure. -/
abbrev authenticatesFailedRegistration : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase authenticatesFailedRegistrationCases
  demands x := x.done = true
  respected := { facts := [(messageIs initialRegistrationKind, true), (failsIntegrity, true), (forEmergencyServices, false)], deed := authenticatesFirst, done := true }
  broken := { facts := [(messageIs initialRegistrationKind, true), (failsIntegrity, true), (forEmergencyServices, false)], deed := authenticatesFirst, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticatesFailedRegistration.watch : Watch authenticatesFailedRegistration where read := networkSteps getsNasMessage

def emergencyRegistrationAsInCases : List StepCase :=
  [([messageIs initialRegistrationKind, failsIntegrity, forEmergencyServices], [], [handlesAsIn "5.5.1.2.3", handlesAsIn "5.4.1.3.5"]),
   ([messageIs updatingKind, failsIntegrity, withEmergencySession], [], [handlesAsIn "5.5.1.3.3", handlesAsIn "5.4.1.3.5"])]
/-- For one for emergency services, and for a mobility and periodic registration update of a UE with an emergency PDU session, the AMF does as 5.5.1.2.3 or 5.5.1.3.3 and 5.4.1.3.5 say. -/
abbrev emergencyRegistrationAsIn : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase emergencyRegistrationAsInCases
  demands x := x.done = true
  respected := { facts := [(messageIs initialRegistrationKind, true), (failsIntegrity, true), (forEmergencyServices, true)], deed := handlesAsIn "5.5.1.2.3", done := true }
  broken := { facts := [(messageIs initialRegistrationKind, true), (failsIntegrity, true), (forEmergencyServices, true)], deed := handlesAsIn "5.5.1.2.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyRegistrationAsIn.watch : Watch emergencyRegistrationAsIn where read := networkSteps getsNasMessage

def mayMapFailedUpdateCases : List StepCase :=
  [([messageIs updatingKind, failsIntegrity, epsContainerVerified], [], [mapsAndSecures])]
/-- If a REGISTRATION REQUEST for mobility and periodic registration update fails the integrity check while the source MME verified its EPS NAS message container IE, the AMF may create a mapped context and take it into use by a security mode control procedure. -/
abbrev mayMapFailedUpdate : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayMapFailedUpdateCases
  demands x := x.done = true
  respected := { facts := [(messageIs updatingKind, true), (failsIntegrity, true), (epsContainerVerified, true)], deed := mapsAndSecures, done := true }
  broken := { facts := [(messageIs updatingKind, true), (failsIntegrity, true), (epsContainerVerified, true)], deed := mapsAndSecures, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayMapFailedUpdate.watch : Watch mayMapFailedUpdate where read := networkSteps getsNasMessage

def authenticatesFailedUpdateCases : List StepCase :=
  [([messageIs updatingKind, failsIntegrity, onlyNonEmergency], [epsContainerVerified], [triggersAuthentication])]
/-- Otherwise, for a UE with only non-emergency PDU sessions, the AMF initiates a primary authentication and key agreement procedure for a new native context. -/
abbrev authenticatesFailedUpdate : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase authenticatesFailedUpdateCases
  demands x := x.done = true
  respected := { facts := [(messageIs updatingKind, true), (failsIntegrity, true), (onlyNonEmergency, true), (epsContainerVerified, false)], deed := triggersAuthentication, done := true }
  broken := { facts := [(messageIs updatingKind, true), (failsIntegrity, true), (onlyNonEmergency, true), (epsContainerVerified, false)], deed := triggersAuthentication, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticatesFailedUpdate.watch : Watch authenticatesFailedUpdate where read := networkSteps getsNasMessage

def securesFailedUpdateCases : List StepCase :=
  [([messageIs updatingKind, failsIntegrity], [withEmergencySession], [runsSmc])]
/-- In both cases the AMF initiates a security mode control procedure. -/
abbrev securesFailedUpdate : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase securesFailedUpdateCases
  demands x := x.done = true
  respected := { facts := [(messageIs updatingKind, true), (failsIntegrity, true), (withEmergencySession, false)], deed := runsSmc, done := true }
  broken := { facts := [(messageIs updatingKind, true), (failsIntegrity, true), (withEmergencySession, false)], deed := runsSmc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securesFailedUpdate.watch : Watch securesFailedUpdate where read := networkSteps getsNasMessage

def keepsContextsAfterFailedAuthenticationCases : List StepCase :=
  [([afterInitialCheck], [], [keeps fiveGmmContext, keeps fiveGContext]),
   ([afterUpdatingCheck], [], [keeps fiveGmmContext, keeps fiveGContext])]
/-- If that authentication is not successful, the AMF keeps the 5GMM-context and the 5G NAS security context, if any, as they were. -/
abbrev keepsContextsAfterFailedAuthentication : Rule (Step authenticationFailsAfterCheck) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase keepsContextsAfterFailedAuthenticationCases
  demands x := x.done = true
  respected := { facts := [(afterInitialCheck, true)], deed := keeps fiveGmmContext, done := true }
  broken := { facts := [(afterInitialCheck, true)], deed := keeps fiveGmmContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsContextsAfterFailedAuthentication.watch : Watch keepsContextsAfterFailedAuthentication where read := networkSteps authenticationFailsAfterCheck

def shouldAuthenticateDeregistrationCases : List StepCase :=
  [([messageIs deregistrationRequestKind, failsIntegrity, canAuthenticate], [forSwitchOff], [authenticatesFirst])]
/-- If a DEREGISTRATION REQUEST not for switch off fails the integrity check and the AMF can initiate an authentication procedure, the AMF should authenticate the subscriber before going on with it. -/
abbrev shouldAuthenticateDeregistration : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldAuthenticateDeregistrationCases
  demands x := x.done = true
  respected := { facts := [(messageIs deregistrationRequestKind, true), (failsIntegrity, true), (canAuthenticate, true), (forSwitchOff, false)], deed := authenticatesFirst, done := true }
  broken := { facts := [(messageIs deregistrationRequestKind, true), (failsIntegrity, true), (canAuthenticate, true), (forSwitchOff, false)], deed := authenticatesFirst, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldAuthenticateDeregistration.watch : Watch shouldAuthenticateDeregistration where read := networkSteps getsNasMessage

def mayIgnoreDeregistrationCases : List StepCase :=
  [([messageIs deregistrationRequestKind, failsIntegrity, forSwitchOff], [], [ignores theMessage, remainsRegistered]),
   ([messageIs deregistrationRequestKind, failsIntegrity, notAuthenticating], [], [ignores theMessage, remainsRegistered])]
/-- If it is for switch off, or the AMF initiates no authentication for any other reason, the AMF may ignore it and stay in 5GMM-REGISTERED. -/
abbrev mayIgnoreDeregistration : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayIgnoreDeregistrationCases
  demands x := x.done = true
  respected := { facts := [(messageIs deregistrationRequestKind, true), (failsIntegrity, true), (forSwitchOff, true)], deed := ignores theMessage, done := true }
  broken := { facts := [(messageIs deregistrationRequestKind, true), (failsIntegrity, true), (forSwitchOff, true)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIgnoreDeregistration.watch : Watch mayIgnoreDeregistration where read := networkSteps getsNasMessage

def rejectsFailedServiceCases : List StepCase :=
  [([messageIs serviceRequestName, failsIntegrity, onlyNonEmergency], [], [rejectsWithNine, keeps fiveGmmContext, keeps fiveGContext]),
   ([messageIs controlPlaneRequestName, failsIntegrity, onlyNonEmergency], [], [rejectsWithNine, keeps fiveGmmContext, keeps fiveGContext])]
/-- If a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST of a UE with only non-emergency PDU sessions fails the integrity check, the AMF sends SERVICE REJECT with 5GMM cause 9 and keeps the 5GMM-context and the 5G NAS security context as they were. -/
abbrev rejectsFailedService : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectsFailedServiceCases
  demands x := x.done = true
  respected := { facts := [(messageIs serviceRequestName, true), (failsIntegrity, true), (onlyNonEmergency, true)], deed := rejectsWithNine, done := true }
  broken := { facts := [(messageIs serviceRequestName, true), (failsIntegrity, true), (onlyNonEmergency, true)], deed := rejectsWithNine, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsFailedService.watch : Watch rejectsFailedService where read := networkSteps getsNasMessage

def maySkipAuthenticationForEmergencyCases : List StepCase :=
  [([messageIs serviceRequestName, failsIntegrity, withEmergencySession], [], [skipsToSmc]),
   ([messageIs controlPlaneRequestName, failsIntegrity, withEmergencySession], [], [skipsToSmc])]
/-- For a UE with an emergency PDU session, the AMF may skip the authentication, even without a 5G NAS security context, and go straight to the security mode control procedure of 5.4.2. -/
abbrev maySkipAuthenticationForEmergency : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase maySkipAuthenticationForEmergencyCases
  demands x := x.done = true
  respected := { facts := [(messageIs serviceRequestName, true), (failsIntegrity, true), (withEmergencySession, true)], deed := skipsToSmc, done := true }
  broken := { facts := [(messageIs serviceRequestName, true), (failsIntegrity, true), (withEmergencySession, true)], deed := skipsToSmc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySkipAuthenticationForEmergency.watch : Watch maySkipAuthenticationForEmergency where read := networkSteps getsNasMessage

def keepsOnlyEmergencySessionCases : List StepCase :=
  [([], [], [releasesNonEmergency])]
/-- Once that service request procedure succeeds, the network releases locally all non-emergency PDU sessions, and not the emergency one. -/
abbrev keepsOnlyEmergencySession : Rule (Step serviceDoneAfterCheck) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase keepsOnlyEmergencySessionCases
  demands x := x.done = true
  respected := { facts := [], deed := releasesNonEmergency, done := true }
  broken := { facts := [], deed := releasesNonEmergency, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsOnlyEmergencySession.watch : Watch keepsOnlyEmergencySession where read := networkSteps serviceDoneAfterCheck

def spareEmergencySessionCases : List StepCase :=
  [([], [], [releasesEmergencySession])]
/-- The emergency PDU session is not released. -/
abbrev spareEmergencySession : Rule (Step serviceDoneAfterCheck) where
  sources := [⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase spareEmergencySessionCases
  demands x := x.done = false
  respected := { facts := [], deed := releasesEmergencySession, done := false }
  broken := { facts := [], deed := releasesEmergencySession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spareEmergencySession.watch : Watch spareEmergencySession where read := networkSteps serviceDoneAfterCheck

end FiveG.Nas
