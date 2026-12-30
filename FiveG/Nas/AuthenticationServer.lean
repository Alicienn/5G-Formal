import FiveG.Nas.CommonReading

/-! What the UE, the AMF, the AUSF and the AAA server support in the primary authentication, and what an EAP server does: the AUSF, or the AAA server of the credentials holder or the default credentials server (24.501 5.4.1.1, 5.4.1.2.1, 5.4.1.2.2, 5.4.1.2.3, 5.4.1.2.3A, 5.4.1.2.3B, 5.4.1.2.3C). What the notes say that the servers give each other asks for nothing. -/
namespace FiveG.Nas

/-! ## What each node supports and holds -/

/-- The node, and what it supports. A gateway that acts on behalf of a device is no UE here. -/
def supportsAuthenticationCases : List StepCase :=
  [([isUe], [actsForN5gc, actsForAun3], [supports eapProcedure, supports akaProcedure, supports akaPrimePeer]),
   ([isNetwork], [], [supports eapProcedure, supports akaProcedure, supports eapOverN12]),
   ([isAusf], [], [supports eapOverN12]),
   ([isAusf, authenticatesN5gc], [], [supports deviceServerO]),
   ([isAusf, authenticatesAun3], [], [supports deviceServerZ])]

/-- The UE and the AMF support the EAP based and the 5G AKA based primary authentication and key agreement procedures; the UE supports acting as EAP-AKA' peer. The AUSF and the AMF support the exchange of EAP messages using N12. An AUSF that supports the authentication of N5GC devices, or of AUN3 devices, supports acting as EAP server of at least one method of 33.501 annex O, or annex Z. -/
abbrev supportsAuthentication : Rule (Step declaresItself) where
  sources := [⟨"24.501", "5.4.1.1"⟩, ⟨"24.501", "5.4.1.2.1"⟩, ⟨"24.501", "5.4.1.2.2.1"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "AUSF"]
  applies x := x.inCase supportsAuthenticationCases
  demands x := x.done = true
  respected := { facts := [(isUe, true), (actsForN5gc, false), (actsForAun3, false)], deed := supports eapProcedure, done := true }
  broken := { facts := [(isUe, true), (actsForN5gc, false), (actsForAun3, false)], deed := supports eapProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsAuthentication.watch : Watch supportsAuthentication where read := onAllNodes (supportsAuthenticationCases.flatMap (·.2.2)) declaresItself

/-- The node, and what it may support. -/
def maySupportMethodsCases : List StepCase :=
  [([isUe], [actsForN5gc, actsForAun3], [supports tlsPeer, supports otherPeer, supports ttlsPeer]),
   ([isAusf], [], [supports akaPrimeServer, supports tlsServer, supports otherServer, supports ttlsServer]),
   ([isAaaServer], [], [supports akaPrimeServer, supports tlsServer, supports otherServer, supports legacyServer])]

/-- The UE may support acting as peer of EAP-TLS, of another EAP method, and of EAP-TTLS with two phases of authentication with a legacy authentication protocol. The AUSF may support acting as server of EAP-AKA', EAP-TLS, another EAP method and EAP-TTLS with two phases; the AAA server of the credentials holder or the default credentials server as server of EAP-AKA', EAP-TLS, another EAP method and a legacy authentication protocol. -/
abbrev maySupportMethods : Rule (Step declaresItself) where
  sources := [⟨"24.501", "5.4.1.2.2.1"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.2.3A.2"⟩]
  strength := .may
  actors := ["UE", "AUSF", "AAA server"]
  applies x := x.inCase maySupportMethodsCases
  demands x := x.done = true
  respected := { facts := [(isUe, true), (actsForN5gc, false), (actsForAun3, false)], deed := supports tlsPeer, done := true }
  broken := { facts := [(isUe, true), (actsForN5gc, false), (actsForAun3, false)], deed := supports tlsPeer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySupportMethods.watch : Watch maySupportMethods where read := onAllNodes (maySupportMethodsCases.flatMap (·.2.2)) declaresItself

/-- The UE with EAP-TTLS. -/
def holdsSpecificSupiCases : List StepCase :=
  [([isUe, usesTtls, snpnMode], [], [hasSpecificSupi])]

/-- When EAP-TTLS with two phases of authentication is used for primary authentication and key agreement in an SNPN, the SUPI of the UE has the SUPI format "network specific identifier". -/
abbrev holdsSpecificSupi : Rule (Step declaresItself) where
  sources := [⟨"24.501", "5.4.1.2.3A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase holdsSpecificSupiCases
  demands x := x.done = true
  respected := { facts := [(isUe, true), (usesTtls, true), (snpnMode, true)], deed := hasSpecificSupi, done := true }
  broken := { facts := [(isUe, true), (usesTtls, true), (snpnMode, true)], deed := hasSpecificSupi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holdsSpecificSupi.watch : Watch holdsSpecificSupi where read := onAllNodes (holdsSpecificSupiCases.flatMap (·.2.2)) declaresItself

/-- The credentials that are used. -/
def hasNoMskIndicationCases : List StepCase :=
  [([isUe, usesTtls, snpnMode, registeredForOnboarding], [], [mskIn defaultCredentials]),
   ([isUe, usesTtls, snpnMode, registeringForOnboarding], [], [mskIn defaultCredentials]),
   ([isUe, usesTtls, snpnMode], [registeredForOnboarding, registeringForOnboarding], [mskIn entryCredentials])]

/-- When EAP-TTLS with two phases of authentication is used in an SNPN, no indication to use MSK for the derivation of KAUSF is in the default UE credentials for primary authentication, if the UE is registering or registered for onboarding services in SNPN, nor in the credentials of the selected entry of the "list of subscriber data", if it is not. -/
abbrev hasNoMskIndication : Rule (Step declaresItself) where
  sources := [⟨"24.501", "5.4.1.2.3A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase hasNoMskIndicationCases
  demands x := x.done = false
  respected := { facts := [(isUe, true), (usesTtls, true), (snpnMode, true), (registeredForOnboarding, true)], deed := mskIn defaultCredentials, done := false }
  broken := { facts := [(isUe, true), (usesTtls, true), (snpnMode, true), (registeredForOnboarding, true)], deed := mskIn defaultCredentials, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hasNoMskIndication.watch : Watch hasNoMskIndication where read := onAllNodes (hasNoMskIndicationCases.flatMap (·.2.2)) declaresItself

/-! ## What an EAP server sends -/

/-- What the server starts, and what it sends. -/
def startsInEapCases : List StepCase :=
  [([toStart eapAkaPrime], [], [comesToSendEap akaChallenge, givesIn snnInput]),
   ([toStart eapIdentification], [], [comesToSendEap eitherIdentity])]

/-- To initiate the procedure with EAP-AKA', the server sends an EAP-request/AKA'-challenge message whose AT_KDF_INPUT is the SNN. If it decides to initiate the EAP based identification, it sends an EAP-Request/Identity or EAP-Request/AKA'-Identity message. -/
abbrev startsInEap : Rule (Step startsEap) where
  sources := [⟨"24.501", "5.4.1.2.2.2"⟩, ⟨"24.501", "5.4.1.2.2.6A"⟩]
  strength := .must
  actors := ["AUSF", "AAA server"]
  applies x := x.inCase startsInEapCases
  demands x := x.done = true
  respected := { facts := [(toStart eapAkaPrime, true)], deed := comesToSendEap akaChallenge, done := true }
  broken := { facts := [(toStart eapAkaPrime, true)], deed := comesToSendEap akaChallenge, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsInEap.watch : Watch startsInEap where read := onServers (startsInEapCases.flatMap (·.2.2)) startsEap

/-- The challenge. -/
def mayAskForResultCases : List StepCase :=
  [([toStart eapAkaPrime], [], [givesIn resultInd])]

/-- The server may include AT_RESULT_IND in the EAP-request/AKA'-challenge message. -/
abbrev mayAskForResult : Rule (Step startsEap) where
  sources := [⟨"24.501", "5.4.1.2.2.2"⟩]
  strength := .may
  actors := ["AUSF", "AAA server"]
  applies x := x.inCase mayAskForResultCases
  demands x := x.done = true
  respected := { facts := [(toStart eapAkaPrime, true)], deed := givesIn resultInd, done := true }
  broken := { facts := [(toStart eapAkaPrime, true)], deed := givesIn resultInd, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskForResult.watch : Watch mayAskForResult where read := onServers (mayAskForResultCases.flatMap (·.2.2)) startsEap

/-- The EAP-response, how it was handled, and the answer. -/
def serverAnswersCases : List StepCase :=
  [([eapIs challengeResponse, byMethod eapAkaPrime, responseAccepted, askedForResult, eapHas resultInd], [], [comesToSendEap akaNotification]),
   ([eapIs challengeResponse, byMethod eapAkaPrime, responseAccepted, askedForResult], [eapHas resultInd], [comesToSendEap eapSuccess, completes primaryAuthentication]),
   ([eapIs challengeResponse, byMethod eapAkaPrime, responseAccepted], [askedForResult], [comesToSendEap eapSuccess, completes primaryAuthentication]),
   ([eapIs challengeResponse, byMethod eapAkaPrime], [responseAccepted], [comesToSendEap akaFailureNotification]),
   ([eapIs akaNotificationResponse, byMethod eapAkaPrime, challengeSucceeded], [], [comesToSendEap eapSuccess, completes primaryAuthentication]),
   ([eapIs akaNotificationResponse, byMethod eapAkaPrime], [challengeSucceeded], [comesToSendEap eapFailure, completes primaryAuthentication]),
   ([usesTtls], [], [performs annexU])]

/-- After an EAP-response/AKA'-challenge message that it handles successfully, the server sends an EAP-request/AKA'-notification message if both the challenge and the response had AT_RESULT_IND; otherwise it sends an EAP-success message and considers the procedure complete. If it does not handle it successfully, it sends an EAP-request/AKA'-notification message that implies failure. After an EAP-response/AKA'-notification message, it sends an EAP-success message if the challenge had been handled successfully, otherwise an EAP-failure message, and considers the procedure complete. With EAP-TTLS with two phases of authentication, the requirements of 33.501 annex U apply. -/
abbrev serverAnswers : Rule (Step serverGets) where
  sources := [⟨"24.501", "5.4.1.2.2.5"⟩, ⟨"24.501", "5.4.1.2.2.7"⟩, ⟨"24.501", "5.4.1.2.2.9"⟩, ⟨"24.501", "5.4.1.2.2.10"⟩, ⟨"24.501", "5.4.1.2.3A.2"⟩]
  strength := .must
  actors := ["AUSF", "AAA server"]
  applies x := x.inCase serverAnswersCases
  demands x := x.done = true
  respected := { facts := [(eapIs challengeResponse, true), (byMethod eapAkaPrime, true), (responseAccepted, true), (askedForResult, true), (eapHas resultInd, true)], deed := comesToSendEap akaNotification, done := true }
  broken := { facts := [(eapIs challengeResponse, true), (byMethod eapAkaPrime, true), (responseAccepted, true), (askedForResult, true), (eapHas resultInd, true)], deed := comesToSendEap akaNotification, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverAnswers.watch : Watch serverAnswers where read := onServers (serverAnswersCases.flatMap (·.2.2)) serverGets

/-- The EAP-response, how it was handled, and what is not sent. -/
def serverAnswersOnlySoCases : List StepCase :=
  [([eapIs challengeResponse, byMethod eapAkaPrime, responseAccepted, askedForResult, eapHas resultInd], [eapIs akaNotificationResponse], [comesToSendEap eapSuccess, completes primaryAuthentication, comesToSendEap akaFailureNotification]),
   ([eapIs challengeResponse, byMethod eapAkaPrime, responseAccepted, askedForResult], [eapHas resultInd], [comesToSendEap akaNotification]),
   ([eapIs challengeResponse, byMethod eapAkaPrime, responseAccepted], [askedForResult], [comesToSendEap akaNotification]),
   ([eapIs challengeResponse, byMethod eapAkaPrime], [responseAccepted, eapIs akaNotificationResponse], [comesToSendEap eapSuccess, completes primaryAuthentication]),
   ([eapIs akaNotificationResponse, byMethod eapAkaPrime, challengeSucceeded], [], [comesToSendEap eapFailure]),
   ([eapIs akaNotificationResponse, byMethod eapAkaPrime], [challengeSucceeded, eapIs challengeResponse], [comesToSendEap eapSuccess])]

/-- The server sends no EAP-success message when it has to send a notification or a failure, no notification when it has to send an EAP-success message, no failure after a success, and does not consider the procedure complete while a notification is to be answered. -/
abbrev serverAnswersOnlySo : Rule (Step serverGets) where
  sources := [⟨"24.501", "5.4.1.2.2.5"⟩, ⟨"24.501", "5.4.1.2.2.7"⟩, ⟨"24.501", "5.4.1.2.2.9"⟩, ⟨"24.501", "5.4.1.2.2.10"⟩]
  strength := .must
  actors := ["AUSF", "AAA server"]
  applies x := x.inCase serverAnswersOnlySoCases
  demands x := x.done = false
  respected := { facts := [(eapIs challengeResponse, true), (byMethod eapAkaPrime, true), (responseAccepted, true), (askedForResult, true), (eapHas resultInd, true), (eapIs akaNotificationResponse, false)], deed := comesToSendEap eapSuccess, done := false }
  broken := { facts := [(eapIs challengeResponse, true), (byMethod eapAkaPrime, true), (responseAccepted, true), (askedForResult, true), (eapHas resultInd, true), (eapIs akaNotificationResponse, false)], deed := comesToSendEap eapSuccess, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverAnswersOnlySo.watch : Watch serverAnswersOnlySo where read := onServers (serverAnswersOnlySoCases.flatMap (·.2.2)) serverGets

/-! ## The keys of an EAP server -/

/-- The server, the method, and the keys. -/
def serverGeneratesCases : List StepCase :=
  [([isAusf, eapIs challengeResponse, byMethod eapAkaPrime, responseAccepted], [], [generates emsk, generatesFrom kausf emsk, generatesFrom kseaf kausf]),
   ([isAusf, byMethod eapTls, generatesKeys], [], [generates emsk, generatesFrom kausf emsk, generatesFrom kseaf kausf]),
   ([isAusf, byMethod otherMethod, generatesKeys], [], [generates emsk, generatesFrom kausf emsk, generatesFrom kseaf kausf]),
   ([isAaaServer, eapIs challengeResponse, byMethod eapAkaPrime, responseAccepted], [], [generates msk]),
   ([isAaaServer, byMethod eapTls, generatesKeys], [], [generates msk]),
   ([isAaaServer, byMethod otherMethod, generatesKeys], [], [generates msk])]

/-- When the EAP-response results in it (for EAP-AKA', an EAP-response/AKA'-challenge message handled successfully), the AUSF that acts as EAP server generates EMSK, the KAUSF from the EMSK and the KSEAF from the KAUSF; the AAA server of the credentials holder or the default credentials server that acts as EAP server generates MSK. -/
abbrev serverGenerates : Rule (Step serverGets) where
  sources := [⟨"24.501", "5.4.1.2.2.5"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩]
  strength := .must
  actors := ["AUSF", "AAA server"]
  applies x := x.inCase serverGeneratesCases
  demands x := x.done = true
  respected := { facts := [(isAusf, true), (eapIs challengeResponse, true), (byMethod eapAkaPrime, true), (responseAccepted, true)], deed := generates emsk, done := true }
  broken := { facts := [(isAusf, true), (eapIs challengeResponse, true), (byMethod eapAkaPrime, true), (responseAccepted, true)], deed := generates emsk, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverGenerates.watch : Watch serverGenerates where read := onServers (serverGeneratesCases.flatMap (·.2.2)) serverGets

end FiveG.Nas
