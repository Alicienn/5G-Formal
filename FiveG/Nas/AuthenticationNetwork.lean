import FiveG.Nas.CommonReading

/-! The primary authentication in the AMF: how it transports the EAP messages, what its messages contain, what it does with the answers of the UE (24.501 5.4.1.2.1 to 5.4.1.2.5, 5.4.1.3.1, 5.4.1.3.2, 5.4.1.3.4, 5.4.1.3.5, 5.4.1.3.7, 8.2.1, 8.2.3, 8.2.5). The timer T3560 is in `CommonProcedures.lean` and `NetworkCompletion.lean`. -/
namespace FiveG.Nas

/-! ## The transport of the EAP messages -/

/-- The EAP message, and the message that transports it. -/
def transportsEapCases : List StepCase :=
  [([eapIs eapRequest], [], [telling (comesToSend authenticationRequestName) eapRequest, setsInfiniteTimer]),
   ([eapIs eapSuccess, intendsToSecure], [], [telling (comesToSend securityCommandName) eapSuccess]),
   ([eapIs eapSuccess], [intendsToSecure], [telling (comesToSend authenticationResultName) eapSuccess]),
   ([eapIs eapFailure], [], [transportsFailure])]

/-- The AMF sends an EAP-request message to the UE in an AUTHENTICATION REQUEST, and sets the authenticator retransmission timer to infinite. It sends an EAP-success message in a SECURITY MODE COMMAND if it intends to initiate a security mode control that brings the new partial context into use, otherwise in an AUTHENTICATION RESULT. It sends an EAP-failure message in an AUTHENTICATION RESULT, an AUTHENTICATION REJECT or a response of the initial 5GMM procedure. -/
abbrev transportsEap : Rule (Step eapReaches) where
  sources := [⟨"24.501", "5.4.1.2.1"⟩, ⟨"24.501", "5.4.1.2.2.6A"⟩, ⟨"24.501", "5.4.1.2.4.1"⟩, ⟨"24.501", "5.4.1.2.4.2"⟩, ⟨"24.501", "5.4.1.2.5.1"⟩, ⟨"24.501", "5.4.1.2.5.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase transportsEapCases
  demands x := x.done = true
  respected := { facts := [(eapIs eapRequest, true)], deed := telling (comesToSend authenticationRequestName) eapRequest, done := true }
  broken := { facts := [(eapIs eapRequest, true)], deed := telling (comesToSend authenticationRequestName) eapRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsEap.watch : Watch transportsEap where read := commonAbout (transportsEapCases.flatMap (·.2.2)) isNetwork eapReaches

/-- The message that does not transport it. -/
def transportsEapOnlySoCases : List StepCase :=
  [([eapIs eapSuccess, intendsToSecure], [], [telling (comesToSend authenticationResultName) eapSuccess]),
   ([eapIs eapSuccess], [intendsToSecure], [telling (comesToSend securityCommandName) eapSuccess])]

/-- The AMF does not send the EAP-success message in an AUTHENTICATION RESULT when a security mode control is to bring the new context into use, nor in a SECURITY MODE COMMAND when none is. -/
abbrev transportsEapOnlySo : Rule (Step eapReaches) where
  sources := [⟨"24.501", "5.4.1.2.1"⟩, ⟨"24.501", "5.4.1.2.5.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase transportsEapOnlySoCases
  demands x := x.done = false
  respected := { facts := [(eapIs eapSuccess, true), (intendsToSecure, true)], deed := telling (comesToSend authenticationResultName) eapSuccess, done := false }
  broken := { facts := [(eapIs eapSuccess, true), (intendsToSecure, true)], deed := telling (comesToSend authenticationResultName) eapSuccess, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsEapOnlySo.watch : Watch transportsEapOnlySo where read := commonAbout (transportsEapOnlySoCases.flatMap (·.2.2)) isNetwork eapReaches

/-- The identity that was used, and how the failure is transported. The exemption for emergency registration is in the clauses on EAP-AKA' and EAP-TLS only. -/
def shouldTransportFailureCases : List StepCase :=
  [([eapIs eapFailure, usedGuti], [declinesIdentification, restartedWithSuci], [telling (comesToSend authenticationResultName) eapFailure, comesToSend identityRequestName]),
   ([eapIs eapFailure, byMethod eapAkaPrime, usedSuci], [during emergencyRegistration], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapAkaPrime, usedSuci], [allowsWithoutIdentity], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapAkaPrime, restartedWithSuci], [during emergencyRegistration], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapAkaPrime, restartedWithSuci], [allowsWithoutIdentity], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapAkaPrime, declinesIdentification], [during emergencyRegistration], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapAkaPrime, declinesIdentification], [allowsWithoutIdentity], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapTls, usedSuci], [during emergencyRegistration], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapTls, usedSuci], [allowsWithoutIdentity], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapTls, restartedWithSuci], [during emergencyRegistration], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapTls, restartedWithSuci], [allowsWithoutIdentity], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapTls, declinesIdentification], [during emergencyRegistration], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, byMethod eapTls, declinesIdentification], [allowsWithoutIdentity], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, usedSuci], [byMethod eapAkaPrime, byMethod eapTls], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, restartedWithSuci], [byMethod eapAkaPrime, byMethod eapTls], [telling (comesToSend authenticationRejectName) eapFailure]),
   ([eapIs eapFailure, declinesIdentification], [byMethod eapAkaPrime, byMethod eapTls], [telling (comesToSend authenticationRejectName) eapFailure])]

/-- If the UE used the 5G-GUTI in the initial NAS message, the network should transport the EAP-failure message in an AUTHENTICATION RESULT and initiate an identification to retrieve the SUCI. If the UE used the SUCI there or in a restarted authentication, or if the network decides not to initiate this identification, it should transport the EAP-failure message in an AUTHENTICATION REJECT. With EAP-AKA' and EAP-TLS, this is not so for an AMF that is configured to allow an emergency registration without user identity. -/
abbrev shouldTransportFailure : Rule (Step eapReaches) where
  sources := [⟨"24.501", "5.4.1.2.2.10"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase shouldTransportFailureCases
  demands x := x.done = true
  respected := { facts := [(eapIs eapFailure, true), (usedGuti, true), (declinesIdentification, false), (restartedWithSuci, false)], deed := telling (comesToSend authenticationResultName) eapFailure, done := true }
  broken := { facts := [(eapIs eapFailure, true), (usedGuti, true), (declinesIdentification, false), (restartedWithSuci, false)], deed := telling (comesToSend authenticationResultName) eapFailure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldTransportFailure.watch : Watch shouldTransportFailure where read := commonAbout (shouldTransportFailureCases.flatMap (·.2.2)) isNetwork eapReaches

/-- The method. -/
def mayTransportFailureOtherwiseCases : List StepCase :=
  [([eapIs eapFailure, byMethod eapAkaPrime, during emergencyRegistration, allowsWithoutIdentity], [], [performs eapInResponse, telling (comesToSend authenticationResultName) eapFailure]),
   ([eapIs eapFailure, byMethod eapTls, during emergencyRegistration, allowsWithoutIdentity], [], [performs eapInResponse, telling (comesToSend authenticationResultName) eapFailure])]

/-- In an emergency registration, an AMF that is configured to allow it without user identity may include the EAP-failure message in a response of the current 5GMM specific procedure or in an AUTHENTICATION RESULT. -/
abbrev mayTransportFailureOtherwise : Rule (Step eapReaches) where
  sources := [⟨"24.501", "5.4.1.2.2.10"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayTransportFailureOtherwiseCases
  demands x := x.done = true
  respected := { facts := [(eapIs eapFailure, true), (byMethod eapAkaPrime, true), (during emergencyRegistration, true), (allowsWithoutIdentity, true)], deed := performs eapInResponse, done := true }
  broken := { facts := [(eapIs eapFailure, true), (byMethod eapAkaPrime, true), (during emergencyRegistration, true), (allowsWithoutIdentity, true)], deed := performs eapInResponse, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTransportFailureOtherwise.watch : Watch mayTransportFailureOtherwise where read := commonAbout (mayTransportFailureOtherwiseCases.flatMap (·.2.2)) isNetwork eapReaches

/-! ## What the messages of the AMF contain -/

/-- The message, and what it has. That a REQUEST without EAP message IE is for 5G AKA, and that an AUTHENTICATION REJECT cannot have the ngKSI of 5.4.1.2.5.2, is said in the reading and in `problems/problems.json`. -/
def fillsAuthenticationCases : List StepCase :=
  [([messageIs authenticationRequestName], [], [givesIn zeroAbba]),
   ([messageIs authenticationRequestName, byMethod fiveGAka], [], [givesIn randIe, givesIn autnIe]),
   ([messageIs authenticationRequestName], [byMethod fiveGAka], [givesEap eapRequest, givesIn theHandedEap, givesIn theSelectedKsi]),
   ([messageIs authenticationResultName], [], [givesIn theHandedEap, givesIn theSelectedKsi]),
   ([messageIs authenticationResultName, eapIs eapSuccess], [], [givesIn abbaIe]),
   ([messageIs authenticationResultName, eapIs eapSuccess, servesAun3], [], [givesIn aun3KeyIe]),
   ([messageIs authenticationResultName, eapIs eapSuccess, servesAun3], [aun3KeyHierarchy], [setsAun3Key masterSessionKey]),
   ([messageIs authenticationResultName, eapIs eapSuccess, servesAun3, aun3KeyHierarchy], [], [setsAun3Key kwagfKey]),
   ([messageIs authenticationRejectName], [byMethod fiveGAka], [givesEap eapFailure, givesIn theHandedEap]),
   ([messageIs securityCommandName, eapIs eapSuccess], [], [givesIn abbaIe, givesIn theSelectedKsi])]

/-- The AUTHENTICATION REQUEST has an ABBA of 2 octets with the value 0000H, and either the EAP-request message to be sent or, for 5G AKA, the RAND and the AUTN. The AUTHENTICATION RESULT has the EAP message to be sent, with an EAP-success message the ABBA, as a SECURITY MODE COMMAND with this message has, and for an AUN3 device then the AUN3 device security key: the Master session key if the device does not support the 5G key hierarchy, the KWAGF key if it does. An EAP message in an AUTHENTICATION REJECT is the EAP-failure message to be sent. The ngKSI is the one selected, along with each EAP message. -/
abbrev fillsAuthentication : Rule (Step sendsAuthentication) where
  sources := [⟨"24.501", "5.4.1.2.2.2"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩, ⟨"24.501", "5.4.1.2.4.2"⟩, ⟨"24.501", "5.4.1.2.5.2"⟩, ⟨"24.501", "5.4.1.3.1"⟩, ⟨"24.501", "5.4.1.3.2"⟩, ⟨"24.501", "8.2.1.2"⟩, ⟨"24.501", "8.2.1.3"⟩, ⟨"24.501", "8.2.1.5"⟩, ⟨"24.501", "8.2.3.2"⟩, ⟨"24.501", "8.2.3.3"⟩, ⟨"24.501", "8.2.5.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase fillsAuthenticationCases
  demands x := x.done = true
  respected := { facts := [(messageIs authenticationRequestName, true)], deed := givesIn zeroAbba, done := true }
  broken := { facts := [(messageIs authenticationRequestName, true)], deed := givesIn zeroAbba, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsAuthentication.watch : Watch fillsAuthentication where read := commonAbout (fillsAuthenticationCases.flatMap (·.2.2)) isNetwork sendsAuthentication

/-- The message, and what it has not. -/
def fillsAuthenticationOnlySoCases : List StepCase :=
  [([messageIs authenticationRequestName], [byMethod fiveGAka, messageIs authenticationRejectName], [givesIn randIe, givesIn autnIe, givesEap eapSuccess, givesEap eapFailure, givesEap eapResponse]),
   ([messageIs authenticationResultName], [messageIs authenticationRequestName], [givesEap eapRequest, givesEap eapResponse]),
   ([messageIs authenticationRejectName], [messageIs authenticationRequestName], [givesEap eapRequest, givesEap eapResponse, givesEap eapSuccess]),
   ([messageIs authenticationResultName, eapIs eapSuccess, servesAun3], [aun3KeyHierarchy], [setsAun3Key kwagfKey]),
   ([messageIs authenticationResultName, eapIs eapSuccess, servesAun3, aun3KeyHierarchy], [], [setsAun3Key masterSessionKey])]

/-- Only a challenge of 5G AKA has the RAND and AUTN IEs. An AUTHENTICATION RESULT has neither an EAP-request nor an EAP-response message, and the key of the kind that the AUN3 device does not use is not given. -/
abbrev fillsAuthenticationOnlySo : Rule (Step sendsAuthentication) where
  sources := [⟨"24.501", "5.4.1.2.5.1"⟩, ⟨"24.501", "5.4.1.2.5.2"⟩, ⟨"24.501", "8.2.1.2"⟩, ⟨"24.501", "8.2.1.3"⟩, ⟨"24.501", "8.2.3.3"⟩, ⟨"24.501", "8.2.5.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase fillsAuthenticationOnlySoCases
  demands x := x.done = false
  respected := { facts := [(messageIs authenticationRequestName, true), (byMethod fiveGAka, false), (messageIs authenticationRejectName, false)], deed := givesIn randIe, done := false }
  broken := { facts := [(messageIs authenticationRequestName, true), (byMethod fiveGAka, false), (messageIs authenticationRejectName, false)], deed := givesIn randIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsAuthenticationOnlySo.watch : Watch fillsAuthenticationOnlySo where read := commonAbout (fillsAuthenticationOnlySoCases.flatMap (·.2.2)) isNetwork sendsAuthentication

/-- The request, and the ngKSI. When the initial NAS message has no ngKSI, nothing is read. -/
def selectsAnotherKsiCases : List StepCase :=
  [([messageIs authenticationRequestName], [byMethod n5gcMethod, byMethod aun3Method], [givesIn anotherKsi]),
   ([messageIs authenticationRequestName, byMethod fiveGAka], [], [givesIn notStoredKsi])]

/-- If an ngKSI is contained in the initial NAS message of the ongoing 5GMM procedure, the network selects a different one for the authentication, unless this is for an N5GC device or an AUN3 device, for which the text does not ask it. A new 5G AKA has another ngKSI than the one stored in the 5G NAS security context of the network after a completed one. -/
abbrev selectsAnotherKsi : Rule (Step sendsAuthentication) where
  sources := [⟨"24.501", "5.4.1.2.2.2"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.2"⟩, ⟨"24.501", "5.4.1.3.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase selectsAnotherKsiCases
  demands x := x.done = true
  respected := { facts := [(messageIs authenticationRequestName, true), (byMethod n5gcMethod, false), (byMethod aun3Method, false)], deed := givesIn anotherKsi, done := true }
  broken := { facts := [(messageIs authenticationRequestName, true), (byMethod n5gcMethod, false), (byMethod aun3Method, false)], deed := givesIn anotherKsi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectsAnotherKsi.watch : Watch selectsAnotherKsi where read := commonAbout (selectsAnotherKsiCases.flatMap (·.2.2)) isNetwork sendsAuthentication

/-! ## The answer of the UE -/

/-- The method, whether the response is valid, and what follows. -/
def handlesResponseCases : List StepCase :=
  [([eapIs eapResponse], [], [performs eapHandling]),
   ([byMethod fiveGAka], [], [performs resStarCheck]),
   ([byMethod fiveGAka, answerValid], [], [creates newPartialContext, stores kamfInContext, comesToSend securityCommandName]),
   ([byMethod fiveGAka], [answerValid], [performs unchangedContexts])]

/-- Upon receipt of an AUTHENTICATION RESPONSE, the network handles the EAP message in it. In 5G AKA, it checks the correctness of RES*; upon success it creates the partial native 5G NAS security context, stores the KAMF in it, and initiates a security mode control to take it into use; if the response is not valid, it keeps the 5GMM context and 5G NAS security context of the UE unchanged. -/
abbrev handlesResponse : Rule (Step (gets authenticationResponseName)) where
  sources := [⟨"24.501", "5.4.1.2.4.3"⟩, ⟨"24.501", "5.4.1.3.1"⟩, ⟨"24.501", "5.4.1.3.4"⟩, ⟨"24.501", "5.4.1.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase handlesResponseCases
  demands x := x.done = true
  respected := { facts := [(eapIs eapResponse, true)], deed := performs eapHandling, done := true }
  broken := { facts := [(eapIs eapResponse, true)], deed := performs eapHandling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesResponse.watch : Watch handlesResponse where read := commonAbout (handlesResponseCases.flatMap (·.2.2)) isNetwork (gets authenticationResponseName)

/-- The identity that was used, no exemption, and the answer. -/
def shouldRefuseResponseCases : List StepCase :=
  [([byMethod fiveGAka, usedGuti], [answerValid, declinesIdentification, restartedWithSuci, during emergencyRegistration], [comesToSend identityRequestName]),
   ([byMethod fiveGAka, usedSuci], [answerValid, during emergencyRegistration], [comesToSend authenticationRejectName]),
   ([byMethod fiveGAka, restartedWithSuci], [answerValid, during emergencyRegistration], [comesToSend authenticationRejectName]),
   ([byMethod fiveGAka, declinesIdentification], [answerValid, during emergencyRegistration], [comesToSend authenticationRejectName]),
   ([byMethod fiveGAka, usedGuti], [answerValid, declinesIdentification, restartedWithSuci, allowsWithoutIdentity], [comesToSend identityRequestName]),
   ([byMethod fiveGAka, usedSuci], [answerValid, allowsWithoutIdentity], [comesToSend authenticationRejectName]),
   ([byMethod fiveGAka, restartedWithSuci], [answerValid, allowsWithoutIdentity], [comesToSend authenticationRejectName]),
   ([byMethod fiveGAka, declinesIdentification], [answerValid, allowsWithoutIdentity], [comesToSend authenticationRejectName])]

/-- If the RES* of 5G AKA is not valid and the UE used the 5G-GUTI in the initial NAS message, the network should initiate an identification to retrieve the SUCI. If the UE used the SUCI there or in a restarted authentication, or if the network decides not to initiate this identification, it should send an AUTHENTICATION REJECT. This is not so for an AMF that is configured to allow an emergency registration without user identity. -/
abbrev shouldRefuseResponse : Rule (Step (gets authenticationResponseName)) where
  sources := [⟨"24.501", "5.4.1.3.5"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase shouldRefuseResponseCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true), (usedGuti, true), (answerValid, false), (declinesIdentification, false), (restartedWithSuci, false), (during emergencyRegistration, false)], deed := comesToSend identityRequestName, done := true }
  broken := { facts := [(byMethod fiveGAka, true), (usedGuti, true), (answerValid, false), (declinesIdentification, false), (restartedWithSuci, false), (during emergencyRegistration, false)], deed := comesToSend identityRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldRefuseResponse.watch : Watch shouldRefuseResponse where read := commonAbout (shouldRefuseResponseCases.flatMap (·.2.2)) isNetwork (gets authenticationResponseName)

/-- The emergency registration. -/
def mayContinueForEmergencyCases : List StepCase :=
  [([byMethod fiveGAka, during emergencyRegistration, allowsWithoutIdentity], [answerValid], [continues specificProcedureName])]

/-- If the RES* is not valid in an emergency registration, an AMF that is configured to allow it without user identity may continue the current 5GMM specific procedure. -/
abbrev mayContinueForEmergency : Rule (Step (gets authenticationResponseName)) where
  sources := [⟨"24.501", "5.4.1.3.4"⟩, ⟨"24.501", "5.4.1.3.5"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayContinueForEmergencyCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true), (during emergencyRegistration, true), (allowsWithoutIdentity, true), (answerValid, false)], deed := continues specificProcedureName, done := true }
  broken := { facts := [(byMethod fiveGAka, true), (during emergencyRegistration, true), (allowsWithoutIdentity, true), (answerValid, false)], deed := continues specificProcedureName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayContinueForEmergency.watch : Watch mayContinueForEmergency where read := commonAbout (mayContinueForEmergencyCases.flatMap (·.2.2)) isNetwork (gets authenticationResponseName)

/-- The SUCI, and the new request. -/
def shouldRestartWithSuciCases : List StepCase :=
  [([authenticationFailed, bringsSuci], [], [comesToSend authenticationRequestName])]

/-- With the SUCI that the identification after an unsuccessful authentication brings, the network should restart the primary authentication and key agreement procedure. -/
abbrev shouldRestartWithSuci : Rule (Step (gets identityResponseName)) where
  sources := [⟨"24.501", "5.4.1.2.2.10"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase shouldRestartWithSuciCases
  demands x := x.done = true
  respected := { facts := [(authenticationFailed, true), (bringsSuci, true)], deed := comesToSend authenticationRequestName, done := true }
  broken := { facts := [(authenticationFailed, true), (bringsSuci, true)], deed := comesToSend authenticationRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldRestartWithSuci.watch : Watch shouldRestartWithSuci where read := commonAbout (shouldRestartWithSuciCases.flatMap (·.2.2)) isNetwork (gets identityResponseName)

/-- The SUCI, and the check. -/
def mayCheckMappingCases : List StepCase :=
  [([authenticationFailed, bringsSuci, usedGuti], [], [performs mappingCheck])]

/-- After an AUTHENTICATION FAILURE with #20 or #26, the network may check, with the SUCI that the identification brings, that the 5G-GUTI originally used corresponded to the correct SUPI. -/
abbrev mayCheckMapping : Rule (Step (gets identityResponseName)) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayCheckMappingCases
  demands x := x.done = true
  respected := { facts := [(authenticationFailed, true), (bringsSuci, true), (usedGuti, true)], deed := performs mappingCheck, done := true }
  broken := { facts := [(authenticationFailed, true), (bringsSuci, true), (usedGuti, true)], deed := performs mappingCheck, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayCheckMapping.watch : Watch mayCheckMapping where read := commonAbout (mayCheckMappingCases.flatMap (·.2.2)) isNetwork (gets identityResponseName)

/-- The access of the connection. -/
def mayAuthenticateAnyTimeCases : List StepCase :=
  [([toInitiate primaryAuthentication, connected .gpp], [], [comesToSend authenticationRequestName]),
   ([toInitiate primaryAuthentication, connected .non], [], [comesToSend authenticationRequestName])]

/-- While the UE is in 5GMM-CONNECTED mode, the network is free to start 5G AKA whenever it wants. -/
abbrev mayAuthenticateAnyTime : Rule (Step initiation) where
  sources := [⟨"24.501", "5.4.1.3.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayAuthenticateAnyTimeCases
  demands x := x.done = true
  respected := { facts := [(toInitiate primaryAuthentication, true), (connected .gpp, true)], deed := comesToSend authenticationRequestName, done := true }
  broken := { facts := [(toInitiate primaryAuthentication, true), (connected .gpp, true)], deed := comesToSend authenticationRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAuthenticateAnyTime.watch : Watch mayAuthenticateAnyTime where read := commonAbout (mayAuthenticateAnyTimeCases.flatMap (·.2.2)) isNetwork initiation

/-! ## The AUTHENTICATION FAILURE -/

/-- The 5GMM cause, and what follows. In 5G AKA, not for an AMF that spares a UE with an emergency PDU session. -/
def handlesFailureCases : List StepCase :=
  [([failureIs 71], [refusedBefore, byMethod fiveGAka], [performs newKsiSelection, sendsSameChallenge]),
   ([failureIs 71, byMethod fiveGAka], [refusedBefore, sparesEmergency], [performs newKsiSelection, sendsSameChallenge]),
   ([failureIs 71, byMethod fiveGAka], [refusedBefore, hasEmergency, establishingEmergency], [performs newKsiSelection, sendsSameChallenge]),
   ([failureIs 21, byMethod fiveGAka], [refusedBefore, sparesEmergency], [performs resynchronisation]),
   ([failureIs 21, byMethod fiveGAka], [refusedBefore, hasEmergency, establishingEmergency], [performs resynchronisation])]

/-- Upon the first receipt of an AUTHENTICATION FAILURE with #71, the network selects a new ngKSI and sends the same challenge or EAP-request message. With #21, it uses the AUTS returned to re-synchronise: the AMF deletes all unused authentication vectors for the SUPI and obtains new ones. This is not so if the AMF chooses not to follow these procedures for a UE that has or establishes an emergency PDU session. -/
abbrev handlesFailure : Rule (Step (gets authenticationFailureName)) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase handlesFailureCases
  demands x := x.done = true
  respected := { facts := [(failureIs 71, true), (refusedBefore, false), (byMethod fiveGAka, false)], deed := performs newKsiSelection, done := true }
  broken := { facts := [(failureIs 71, true), (refusedBefore, false), (byMethod fiveGAka, false)], deed := performs newKsiSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesFailure.watch : Watch handlesFailure where read := commonAbout (handlesFailureCases.flatMap (·.2.2)) isNetwork (gets authenticationFailureName)

/-- The 5GMM cause, and the option. -/
def mayAnswerFailureCases : List StepCase :=
  [([failureIs 20, byMethod fiveGAka], [refusedBefore], [comesToSend identityRequestName]),
   ([failureIs 26, byMethod fiveGAka], [refusedBefore], [comesToSend identityRequestName]),
   ([failureIs 21, byMethod fiveGAka], [], [performs newParameters])]

/-- Upon the first receipt of an AUTHENTICATION FAILURE with #20 or #26, the network may initiate an identification to obtain the SUCI. With #21, the core network may renegotiate with the UDM or AUSF and provide the UE with new authentication parameters. -/
abbrev mayAnswerFailure : Rule (Step (gets authenticationFailureName)) where
  sources := [⟨"24.501", "5.4.1.3.4"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayAnswerFailureCases
  demands x := x.done = true
  respected := { facts := [(failureIs 20, true), (byMethod fiveGAka, true), (refusedBefore, false)], deed := comesToSend identityRequestName, done := true }
  broken := { facts := [(failureIs 20, true), (byMethod fiveGAka, true), (refusedBefore, false)], deed := comesToSend identityRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAnswerFailure.watch : Watch mayAnswerFailure where read := commonAbout (mayAnswerFailureCases.flatMap (·.2.2)) isNetwork (gets authenticationFailureName)

/-- The emergency PDU session, and the options. -/
def maySpareEmergencyCases : List StepCase :=
  [([byMethod fiveGAka, hasEmergency], [], [telling (comesToSend securityCommandName) nullProtection, aborts primaryAuthentication, uses currentContext]),
   ([byMethod fiveGAka, establishingEmergency], [], [telling (comesToSend securityCommandName) nullProtection, aborts primaryAuthentication, uses currentContext])]

/-- If the UE has or establishes an emergency PDU session, the AMF need not follow the procedures for the authentication failure: it may answer the AUTHENTICATION FAILURE with a security mode control that selects 5G-IA0 and 5G-EA0, or abort the procedure and continue using the current security context. -/
abbrev maySpareEmergency : Rule (Step (gets authenticationFailureName)) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase maySpareEmergencyCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true), (hasEmergency, true)], deed := telling (comesToSend securityCommandName) nullProtection, done := true }
  broken := { facts := [(byMethod fiveGAka, true), (hasEmergency, true)], deed := telling (comesToSend securityCommandName) nullProtection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySpareEmergency.watch : Watch maySpareEmergency where read := commonAbout (maySpareEmergencyCases.flatMap (·.2.2)) isNetwork (gets authenticationFailureName)

/-- The emergency PDU session, and what follows. -/
def releasesOthersInFailureCases : List StepCase :=
  [([byMethod fiveGAka, hasEmergency, sparesEmergency], [establishingSession], [tellsSmfReleaseOfOthers]),
   ([byMethod fiveGAka, establishingEmergency, sparesEmergency], [establishingSession], [tellsSmfReleaseOfOthers]),
   ([byMethod fiveGAka, hasEmergency, sparesEmergency], [], [considersEmergency]),
   ([byMethod fiveGAka, establishingEmergency, sparesEmergency], [], [considersEmergency])]

/-- An AMF that so spares the UE indicates to the SMF to release all non-emergency PDU sessions, if any, unless a PDU session establishment is ongoing, and behaves as if the UE is registered for emergency services. -/
abbrev releasesOthersInFailure : Rule (Step (gets authenticationFailureName)) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase releasesOthersInFailureCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true), (hasEmergency, true), (sparesEmergency, true), (establishingSession, false)], deed := tellsSmfReleaseOfOthers, done := true }
  broken := { facts := [(byMethod fiveGAka, true), (hasEmergency, true), (sparesEmergency, true), (establishingSession, false)], deed := tellsSmfReleaseOfOthers, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesOthersInFailure.watch : Watch releasesOthersInFailure where read := commonAbout (releasesOthersInFailureCases.flatMap (·.2.2)) isNetwork (gets authenticationFailureName)

/-- The emergency PDU session. -/
def waitsToReleaseOthersCases : List StepCase :=
  [([byMethod fiveGAka, hasEmergency, sparesEmergency, establishingSession], [], [tellsSmfReleaseOfOthers]),
   ([byMethod fiveGAka, establishingEmergency, sparesEmergency, establishingSession], [], [tellsSmfReleaseOfOthers])]

/-- While a PDU session establishment is ongoing, the AMF does not yet indicate to the SMF to release the non-emergency PDU sessions. -/
abbrev waitsToReleaseOthers : Rule (Step (gets authenticationFailureName)) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase waitsToReleaseOthersCases
  demands x := x.done = false
  respected := { facts := [(byMethod fiveGAka, true), (hasEmergency, true), (sparesEmergency, true), (establishingSession, true)], deed := tellsSmfReleaseOfOthers, done := false }
  broken := { facts := [(byMethod fiveGAka, true), (hasEmergency, true), (sparesEmergency, true), (establishingSession, true)], deed := tellsSmfReleaseOfOthers, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsToReleaseOthers.watch : Watch waitsToReleaseOthers where read := commonAbout (waitsToReleaseOthersCases.flatMap (·.2.2)) isNetwork (gets authenticationFailureName)

/-- The result of the check, and the answer. -/
def shouldFollowMappingCases : List StepCase :=
  [([mappingWrong], [sparesEmergency], [comesToSend authenticationRequestName]),
   ([mappingWrong], [hasEmergency, establishingEmergency], [comesToSend authenticationRequestName]),
   ([], [mappingWrong, sparesEmergency], [comesToSend authenticationRejectName]),
   ([], [mappingWrong, hasEmergency, establishingEmergency], [comesToSend authenticationRejectName])]

/-- If the mapping of the 5G-GUTI to the SUPI was incorrect, the network should send a new AUTHENTICATION REQUEST; if it was correct, it should terminate the procedure with an AUTHENTICATION REJECT. -/
abbrev shouldFollowMapping : Rule (Step mappingChecked) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase shouldFollowMappingCases
  demands x := x.done = true
  respected := { facts := [(mappingWrong, true), (sparesEmergency, false)], deed := comesToSend authenticationRequestName, done := true }
  broken := { facts := [(mappingWrong, true), (sparesEmergency, false)], deed := comesToSend authenticationRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldFollowMapping.watch : Watch shouldFollowMapping where read := commonAbout (shouldFollowMappingCases.flatMap (·.2.2)) isNetwork mappingChecked

/-- The new request. -/
def authenticatesAfterSynchronisationCases : List StepCase :=
  [([], [sparesEmergency], [comesToSend authenticationRequestName]),
   ([], [hasEmergency, establishingEmergency], [comesToSend authenticationRequestName])]

/-- When the re-synchronisation is complete, the network initiates the 5G AKA based primary authentication and key agreement procedure. -/
abbrev authenticatesAfterSynchronisation : Rule (Step resynchronised) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase authenticatesAfterSynchronisationCases
  demands x := x.done = true
  respected := { facts := [(sparesEmergency, false)], deed := comesToSend authenticationRequestName, done := true }
  broken := { facts := [(sparesEmergency, false)], deed := comesToSend authenticationRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticatesAfterSynchronisation.watch : Watch authenticatesAfterSynchronisation where read := commonAbout (authenticatesAfterSynchronisationCases.flatMap (·.2.2)) isNetwork resynchronised

end FiveG.Nas
