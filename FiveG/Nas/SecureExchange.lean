import FiveG.Nas.CommonReading

/-! The secure exchange of NAS messages and the change of keys (24.501 4.4.2.5, 4.4.2.6): how each NAS message is protected once it is there, how it is set up after a change from S1 mode and in a new NAS signalling connection, and how long it lasts. -/
namespace FiveG.Nas

/-! ## Every message of the secure exchange -/

def ueProtectsAllCases : List StepCase :=
  [([contextInUse], [messageIs securityCompleteName], [protects withCurrentContext]),
   ([secureExchange], [messageIs securityCompleteName], [protects withCurrentContext])]
/-- Once it holds a valid context taken into use, or once the secure exchange is there, the UE integrity protects each NAS message with the current context; the SECURITY MODE COMPLETE goes as 4.4.2.6 says. -/
abbrev ueProtectsAll : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩, ⟨"24.501", "4.4.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueProtectsAllCases
  demands x := x.done = true
  respected := { facts := [(contextInUse, true), (messageIs securityCompleteName, false)], deed := protects withCurrentContext, done := true }
  broken := { facts := [(contextInUse, true), (messageIs securityCompleteName, false)], deed := protects withCurrentContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueProtectsAll.watch : Watch ueProtectsAll where read := ueSteps sendsNasMessage

def amfProtectsAllCases : List StepCase :=
  [([secureExchange], [messageIs securityCommandName], [protects withCurrentContext])]
/-- Once the secure exchange is there for the NAS signalling connection, the AMF integrity protects each NAS message with the current context; the SECURITY MODE COMMAND goes as 4.4.2.6 says. -/
abbrev amfProtectsAll : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩, ⟨"24.501", "4.4.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfProtectsAllCases
  demands x := x.done = true
  respected := { facts := [(secureExchange, true), (messageIs securityCommandName, false)], deed := protects withCurrentContext, done := true }
  broken := { facts := [(secureExchange, true), (messageIs securityCommandName, false)], deed := protects withCurrentContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfProtectsAll.watch : Watch amfProtectsAll where read := networkSteps sendsNasMessage

def ueCiphersAllCases : List StepCase :=
  [([secureExchange], [allowedUnciphered, messageIs securityCompleteName], [protects cipheringCurrent])]
/-- With the secure exchange there, the UE ciphers each NAS message with the current context, save those that the text explicitly allows unciphered; the SECURITY MODE COMPLETE goes as 4.4.2.6 says. -/
abbrev ueCiphersAll : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩, ⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueCiphersAllCases
  demands x := x.done = true
  respected := { facts := [(secureExchange, true), (allowedUnciphered, false), (messageIs securityCompleteName, false)], deed := protects cipheringCurrent, done := true }
  broken := { facts := [(secureExchange, true), (allowedUnciphered, false), (messageIs securityCompleteName, false)], deed := protects cipheringCurrent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueCiphersAll.watch : Watch ueCiphersAll where read := ueSteps sendsNasMessage

def amfCiphersAllCases : List StepCase :=
  [([secureExchange], [messageIs securityCommandName], [protects cipheringCurrent])]
/-- With the secure exchange there, the AMF ciphers each NAS message with the current context, save the SECURITY MODE COMMAND. -/
abbrev amfCiphersAll : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩, ⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfCiphersAllCases
  demands x := x.done = true
  respected := { facts := [(secureExchange, true), (messageIs securityCommandName, false)], deed := protects cipheringCurrent, done := true }
  broken := { facts := [(secureExchange, true), (messageIs securityCommandName, false)], deed := protects cipheringCurrent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfCiphersAll.watch : Watch amfCiphersAll where read := networkSteps sendsNasMessage

def reauthenticationProtectedCases : List StepCase :=
  [([inReauthentication, holdsCurrent], [], [protects withCurrentContext, protects cipheringCurrent])]
/-- The messages of an authentication that the AMF initiated for a new context are integrity protected and ciphered with the current context, if there is one. -/
abbrev reauthenticationProtected : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.2.6"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase reauthenticationProtectedCases
  demands x := x.done = true
  respected := { facts := [(inReauthentication, true), (holdsCurrent, true)], deed := protects withCurrentContext, done := true }
  broken := { facts := [(inReauthentication, true), (holdsCurrent, true)], deed := protects withCurrentContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reauthenticationProtected.watch : Watch reauthenticationProtected where read := fun es => ueSteps sendsNasMessage .whole es ++ networkSteps sendsNasMessage .whole es

def currentUntilCommandCases : List StepCase :=
  [([newContextWaiting, holdsCurrent], [messageIs securityCommandName, messageIs securityCompleteName], [protects withCurrentContext])]
/-- Until the AMF initiates a security mode control procedure, the UE and the AMF go on protecting with the current context, not with a new one that waits. -/
abbrev currentUntilCommand : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.2.6"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase currentUntilCommandCases
  demands x := x.done = true
  respected := { facts := [(newContextWaiting, true), (holdsCurrent, true), (messageIs securityCommandName, false), (messageIs securityCompleteName, false)], deed := protects withCurrentContext, done := true }
  broken := { facts := [(newContextWaiting, true), (holdsCurrent, true), (messageIs securityCommandName, false), (messageIs securityCompleteName, false)], deed := protects withCurrentContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentUntilCommand.watch : Watch currentUntilCommand where read := fun es => ueSteps sendsNasMessage .whole es ++ networkSteps sendsNasMessage .whole es

/-! ## After a change from S1 mode -/

def requestWithMappedCases : List StepCase :=
  [([], [], [protects withMappedContext, handlesAsIn "4.4.6", handlesAsIn "5.5.1.3.2"])]
/-- After the inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode, the UE integrity protects the REGISTRATION REQUEST with the mapped context, and protects it further as 4.4.6 and 5.5.1.3.2 say. -/
abbrev requestWithMapped : Rule (Step sendsRequestAfterS1) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestWithMappedCases
  demands x := x.done = true
  respected := { facts := [], deed := protects withMappedContext, done := true }
  broken := { facts := [], deed := protects withMappedContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestWithMapped.watch : Watch requestWithMapped where read := ueSteps sendsRequestAfterS1

def nativeMeansCommandCases : List StepCase :=
  [([choosesNative], [], [runsSmc])]
/-- If the AMF that receives this REGISTRATION REQUEST decides to take the native context into use, it performs a security mode control procedure. -/
abbrev nativeMeansCommand : Rule (Step getsRequestAfterS1) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nativeMeansCommandCases
  demands x := x.done = true
  respected := { facts := [(choosesNative, true)], deed := runsSmc, done := true }
  broken := { facts := [(choosesNative, true)], deed := runsSmc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeMeansCommand.watch : Watch nativeMeansCommand where read := networkSteps getsRequestAfterS1

def idleRequestWithNativeCases : List StepCase :=
  [([fromS1Idle, singleRegistration, hasValidNative], [], [protects withNativeContext, givesKsiOfContext]),
   ([fromS1Idle, singleRegistration], [hasValidNative], [sendsUnprotected])]
/-- At an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode, a UE in single-registration mode with a valid native context integrity protects the REGISTRATION REQUEST with it and includes its ngKSI; without one, it sends the REGISTRATION REQUEST unprotected and unciphered. -/
abbrev idleRequestWithNative : Rule (Step sendsInitialMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleRequestWithNativeCases
  demands x := x.done = true
  respected := { facts := [(fromS1Idle, true), (singleRegistration, true), (hasValidNative, true)], deed := protects withNativeContext, done := true }
  broken := { facts := [(fromS1Idle, true), (singleRegistration, true), (hasValidNative, true)], deed := protects withNativeContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleRequestWithNative.watch : Watch idleRequestWithNative where read := ueSteps sendsInitialMessage

def amfChecksInitialCases : List StepCase :=
  [([fromS1Idle, nativeKsiGiven], [], [performs ksiAvailability, performs macVerification]),
   ([], [cameUnprotected], [performs ksiAvailability, performs macVerification])]
/-- The AMF checks whether the ngKSI of the initial NAS message, among them the REGISTRATION REQUEST from S1 mode with a native ngKSI, belongs to a context it holds, and verifies the MAC. -/
abbrev amfChecksInitial : Rule (Step getsInitialMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfChecksInitialCases
  demands x := x.done = true
  respected := { facts := [(fromS1Idle, true), (nativeKsiGiven, true)], deed := performs ksiAvailability, done := true }
  broken := { facts := [(fromS1Idle, true), (nativeKsiGiven, true)], deed := performs ksiAvailability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfChecksInitial.watch : Watch amfChecksInitial where read := networkSteps getsInitialMessage

def amfResecuresFromS1Cases : List StepCase :=
  [([fromS1Idle, nativeKsiGiven, verifiedAtAmf], [], [deletes epsOfMme, acceptsSecurelyOrSecures])]
/-- When that REGISTRATION REQUEST from S1 mode passes both, the AMF deletes the EPS security context of the source MME and sets up the secure exchange again: a REGISTRATION ACCEPT protected and ciphered with the native context, or a security mode control procedure. -/
abbrev amfResecuresFromS1 : Rule (Step getsInitialMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfResecuresFromS1Cases
  demands x := x.done = true
  respected := { facts := [(fromS1Idle, true), (nativeKsiGiven, true), (verifiedAtAmf, true)], deed := deletes epsOfMme, done := true }
  broken := { facts := [(fromS1Idle, true), (nativeKsiGiven, true), (verifiedAtAmf, true)], deed := deletes epsOfMme, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfResecuresFromS1.watch : Watch amfResecuresFromS1 where read := networkSteps getsInitialMessage

def amfMayResecureCases : List StepCase :=
  [([verifiedAtAmf], [fromS1Idle], [repliesSecurelyOrSecures])]
/-- When an initial NAS message of a new NAS signalling connection passes both, the AMF may set up the secure exchange again: by a reply integrity protected and ciphered with the current context, or by a security mode control procedure. -/
abbrev amfMayResecure : Rule (Step getsInitialMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayResecureCases
  demands x := x.done = true
  respected := { facts := [(verifiedAtAmf, true), (fromS1Idle, false)], deed := repliesSecurelyOrSecures, done := true }
  broken := { facts := [(verifiedAtAmf, true), (fromS1Idle, false)], deed := repliesSecurelyOrSecures, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayResecure.watch : Watch amfMayResecure where read := networkSteps getsInitialMessage

def amfAnswersUnprotectedCases : List StepCase :=
  [([fromS1Idle, cameUnprotected, supportsN26], [epsNullAlgorithms], [mapsOrAuthenticates]),
   ([fromS1Idle, cameUnprotected, supportsN26, epsNullAlgorithms], [], [triggersAuthentication]),
   ([fromS1Idle, cameUnprotected], [supportsN26], [triggersAuthentication])]
/-- When the REGISTRATION REQUEST from S1 mode in 5GMM-IDLE mode comes unprotected: with N26, the AMF creates a fresh mapped context or triggers a primary authentication, unless the EPS security context of the source MME has EIA0 and EEA0, when it triggers the authentication; without N26, it triggers the authentication. -/
abbrev amfAnswersUnprotected : Rule (Step getsInitialMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfAnswersUnprotectedCases
  demands x := x.done = true
  respected := { facts := [(fromS1Idle, true), (cameUnprotected, true), (supportsN26, true), (epsNullAlgorithms, false)], deed := mapsOrAuthenticates, done := true }
  broken := { facts := [(fromS1Idle, true), (cameUnprotected, true), (supportsN26, true), (epsNullAlgorithms, false)], deed := mapsOrAuthenticates, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAnswersUnprotected.watch : Watch amfAnswersUnprotected where read := networkSteps getsInitialMessage

def freshContextByCommandCases : List StepCase :=
  [([], [], [runsSmc])]
/-- The fresh context is taken into use by a security mode control procedure that the AMF initiates. -/
abbrev freshContextByCommand : Rule (Step freshContextReady) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase freshContextByCommandCases
  demands x := x.done = true
  respected := { facts := [], deed := runsSmc, done := true }
  broken := { facts := [], deed := runsSmc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def freshContextByCommand.watch : Watch freshContextByCommand where read := networkSteps freshContextReady

/-! ## How long the secure exchange lasts -/

def exchangeOutlivesHandoverCases : List StepCase :=
  [([], [], [keepsSecureExchange])]
/-- The secure exchange of NAS messages goes on after an N1 mode to N1 mode handover. -/
abbrev exchangeOutlivesHandover : Rule (Step handoverDone) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase exchangeOutlivesHandoverCases
  demands x := x.done = true
  respected := { facts := [], deed := keepsSecureExchange, done := true }
  broken := { facts := [], deed := keepsSecureExchange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exchangeOutlivesHandover.watch : Watch exchangeOutlivesHandover where read := fun es => ueSteps handoverDone .whole es ++ networkSteps handoverDone .whole es

def exchangeEndsCases : List StepCase :=
  [([], [], [endsSecureExchange])]
/-- It ends when the NAS signalling connection is released, or after an inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode. -/
abbrev exchangeEnds : Rule (Step exchangeCut) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase exchangeEndsCases
  demands x := x.done = true
  respected := { facts := [], deed := endsSecureExchange, done := true }
  broken := { facts := [], deed := endsSecureExchange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exchangeEnds.watch : Watch exchangeEnds where read := fun es => ueSteps exchangeCut .whole es ++ networkSteps exchangeCut .whole es

def initialWithCurrentCases : List StepCase :=
  [([hasValidContext], [fromS1Idle], [protects withCurrentContext, handlesAsIn "4.4.6", givesKsiOfContext])]
/-- A UE in 5GMM-IDLE mode that holds a valid current context integrity protects with it the initial NAS message of a new NAS signalling connection, protects it further as 4.4.6 says, and includes the ngKSI of that context. -/
abbrev initialWithCurrent : Rule (Step sendsInitialMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase initialWithCurrentCases
  demands x := x.done = true
  respected := { facts := [(hasValidContext, true), (fromS1Idle, false)], deed := protects withCurrentContext, done := true }
  broken := { facts := [(hasValidContext, true), (fromS1Idle, false)], deed := protects withCurrentContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialWithCurrent.watch : Watch initialWithCurrent where read := ueSteps sendsInitialMessage

def multipleRegistrationsCases : List StepCase :=
  [([], [], [followsMultipleRegistration])]
/-- In multiple registrations, the AMF and the UE behave as 33.501 6.3.2 says. -/
abbrev multipleRegistrations : Rule (Step registersAgain) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase multipleRegistrationsCases
  demands x := x.done = true
  respected := { facts := [], deed := followsMultipleRegistration, done := true }
  broken := { facts := [], deed := followsMultipleRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multipleRegistrations.watch : Watch multipleRegistrations where read := fun es => ueSteps registersAgain .whole es ++ networkSteps registersAgain .whole es

end FiveG.Nas
