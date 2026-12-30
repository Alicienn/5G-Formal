import FiveG.Nas.SecurityModeUe

/-! The primary authentication in the UE: what it does with an AUTHENTICATION REQUEST, and what its answer contains (24.501 5.4.1.2.1 to 5.4.1.2.4, 5.4.1.3.1, 5.4.1.3.3, 5.4.1.3.6, 5.4.1.3.7, 8.2.2, 8.2.4). An ME without its USIM, a W-AGF on behalf of an N5GC device and a 5G-RG on behalf of an AUN3 device are UEs here. -/
namespace FiveG.Nas

/-- The method and the credentials that contain an indication to use MSK for the derivation of KAUSF: those in the USIM for EAP-AKA'; for the other methods the default UE credentials if the UE is registering or registered for onboarding services in SNPN, otherwise those in the selected entry of the "list of subscriber data". -/
def byMsk : List (List Act × List Act) :=
  [([byMethod eapAkaPrime, snpnMode, mskIn usimCredentials], [byMethod eapTls, byMethod otherMethod]),
   ([byMethod eapTls, snpnMode, inOnboarding, mskIn defaultCredentials], [byMethod otherMethod]),
   ([byMethod eapTls, snpnMode, mskIn entryCredentials], [inOnboarding, byMethod otherMethod]),
   ([byMethod otherMethod, inOnboarding, mskIn defaultCredentials], []),
   ([byMethod otherMethod, mskIn entryCredentials], [inOnboarding])]

/-- The method, when there is no such indication, or for EAP-AKA' and EAP-TLS when the UE does not operate in SNPN access operation mode. -/
def byEmsk : List (List Act × List Act) :=
  [([byMethod eapAkaPrime], [snpnMode, byMethod eapTls, byMethod otherMethod]),
   ([byMethod eapAkaPrime], [mskIn usimCredentials, byMethod eapTls, byMethod otherMethod]),
   ([byMethod eapTls], [snpnMode, byMethod otherMethod]),
   ([byMethod eapTls, inOnboarding], [mskIn defaultCredentials, byMethod otherMethod]),
   ([byMethod eapTls], [inOnboarding, mskIn entryCredentials, byMethod otherMethod]),
   ([byMethod otherMethod, inOnboarding], [mskIn defaultCredentials]),
   ([byMethod otherMethod], [inOnboarding, mskIn entryCredentials])]

/-! ## The checks -/

/-- The challenge, and the check. -/
def checksChallengeCases : List StepCase :=
  [([byMethod fiveGAka], [], [performs challengeCheck, performs ngKsiCheck]),
   ([byMethod fiveGAka], [sameRand], [passesToUsim randAndAutn]),
   ([eapIs akaChallenge, byMethod eapAkaPrime], [], [performs usimCheck, performs kdfCheck]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, eapHas kdfOne], [], [performs snnCheck]),
   ([eapIs akaChallenge, byMethod eapAkaPrime], [eapHas kdfOne], [performs incorrectAutnHandling]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, hasUsim, eapHas kdfOne], [finds snnFailure], [performs rfcHandling])]

/-- In 5G AKA the UE checks RAND, AUTN and ngKSI, and the ME checks that the ngKSI is not already in use and passes RAND and AUTN to the USIM, unless the RAND is the stored one. Upon an EAP-request/AKA'-challenge message, the UE checks whether it has a USIM and checks the key derivation function; if its value is 1, the UE checks the network name against the SNN and the identity of the network, otherwise it acts as for an incorrect AUTN. If a USIM is present and the SNN check is successful, it handles the message as RFC 5448 says. -/
abbrev checksChallenge : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.2"⟩, ⟨"24.501", "5.4.1.2.2.3"⟩, ⟨"24.501", "5.4.1.2.2.12"⟩, ⟨"24.501", "5.4.1.3.3"⟩, ⟨"24.501", "5.4.1.3.6"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase checksChallengeCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true)], deed := performs challengeCheck, done := true }
  broken := { facts := [(byMethod fiveGAka, true)], deed := performs challengeCheck, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksChallenge.watch : Watch checksChallenge where read := commonAbout (checksChallengeCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The EAP-request, and who handles it. -/
def handlesRequestCases : List StepCase :=
  [([eapIs eapRequest], [duplicateEap, actsForN5gc, actsForAun3], [performs eapHandling]),
   ([eapIs eapRequest, duplicateEap], [actsForN5gc, actsForAun3], [performs duplicateHandling]),
   ([eapIs eapRequest, usesTtls, snpnMode], [actsForN5gc, actsForAun3], [performs annexU]),
   ([eapIs eapRequest, actsForN5gc], [], [passesToDevice anEapMessage]),
   ([eapIs eapRequest, actsForAun3], [], [passesToDevice anEapMessage])]

/-- The UE handles the EAP message received in an AUTHENTICATION REQUEST, and a duplicate of an EAP message as RFC 3748 says. With EAP-TTLS with two phases of authentication in an SNPN, the requirements of 33.501 annex U apply. A W-AGF acting on behalf of an N5GC device and a 5G-RG acting on behalf of an AUN3 device provide the EAP-request message to the device. -/
abbrev handlesRequest : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.1"⟩, ⟨"24.501", "5.4.1.2.3A.2"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩, ⟨"24.501", "5.4.1.2.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "W-AGF", "5G-RG"]
  applies x := x.inCase handlesRequestCases
  demands x := x.done = true
  respected := { facts := [(eapIs eapRequest, true), (duplicateEap, false), (actsForN5gc, false), (actsForAun3, false)], deed := performs eapHandling, done := true }
  broken := { facts := [(eapIs eapRequest, true), (duplicateEap, false), (actsForN5gc, false), (actsForAun3, false)], deed := performs eapHandling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesRequest.watch : Watch handlesRequest where read := commonAbout (handlesRequestCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- What is not passed on. -/
def keepsFromUsimOrDeviceCases : List StepCase :=
  [([byMethod fiveGAka, sameRand], [], [passesToUsim randAndAutn]),
   ([actsForN5gc], [], [passesToDevice ngKsi, passesToDevice theAbba]),
   ([actsForAun3], [], [passesToDevice ngKsi, passesToDevice theAbba])]

/-- If the stored RAND is equal to the one received, the ME does not pass the RAND to the USIM. The W-AGF acting on behalf of the N5GC device and the 5G-RG acting on behalf of the AUN3 device do not forward the ngKSI value or the ABBA value to the device. -/
abbrev keepsFromUsimOrDevice : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩, ⟨"24.501", "5.4.1.3.3"⟩]
  strength := .must
  actors := ["UE", "ME", "W-AGF", "5G-RG"]
  applies x := x.inCase keepsFromUsimOrDeviceCases
  demands x := x.done = false
  respected := { facts := [(byMethod fiveGAka, true), (sameRand, true)], deed := passesToUsim randAndAutn, done := false }
  broken := { facts := [(byMethod fiveGAka, true), (sameRand, true)], deed := passesToUsim randAndAutn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsFromUsimOrDevice.watch : Watch keepsFromUsimOrDevice where read := commonAbout (keepsFromUsimOrDeviceCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- When the UE determines the identity of a network: for the network name check of EAP-AKA' when it does not operate in SNPN access operation mode; upon a successful challenge of 5G AKA. -/
def identityFor : List (List Act × List Act) :=
  [([eapIs akaChallenge, byMethod eapAkaPrime, eapHas kdfOne], [snpnMode, byMethod fiveGAka]),
   ([byMethod fiveGAka, challengeAccepted], [])]

/-- The cell, the identities that are valid, and the identity used. -/
def usesIdentityOfNetworkCases : List StepCase :=
  identityFor.flatMap (fun (so, no) =>
  [(so, no ++ [movedWhileConnected], [usesNetworkIdentity ofSelected]),
   (so ++ [movedWhileConnected], no ++ [sharedCell], [usesNetworkIdentity ofBroadcast]),
   (so ++ [movedWhileConnected, sharedCell, hasValidGuti], no, [usesNetworkIdentity ofGuti5g])]) ++
  [([eapIs akaChallenge, byMethod eapAkaPrime, eapHas kdfOne, movedWhileConnected, sharedCell, hasValid4gGuti], [snpnMode, hasValidGuti, byMethod fiveGAka], [usesNetworkIdentity ofGuti4g]),
   ([byMethod fiveGAka, challengeAccepted, movedWhileConnected, sharedCell, hasValid4gGuti], [hasValidGuti], [usesNetworkIdentity ofGuti4g]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, eapHas kdfOne, snpnMode], [byMethod fiveGAka], [usesNetworkIdentity ofSelected])]

/-- The identity that the UE uses is that of the selected PLMN or SNPN when it moves from 5GMM-IDLE to 5GMM-CONNECTED mode, until the first handover. After a handover or an inter-system change to N1 mode in 5GMM-CONNECTED mode, it is the one of the broadcast system information if the target cell is not a shared network cell; in a shared one, it is that of the valid 5G-GUTI, or of the valid 4G-GUTI if there is no valid 5G-GUTI. For the network name check in SNPN access operation mode, it is always that of the selected SNPN. -/
abbrev usesIdentityOfNetwork : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.2"⟩, ⟨"24.501", "5.4.1.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesIdentityOfNetworkCases
  demands x := x.done = true
  respected := { facts := [(eapIs akaChallenge, true), (byMethod eapAkaPrime, true), (eapHas kdfOne, true), (snpnMode, false), (byMethod fiveGAka, false), (movedWhileConnected, false)], deed := usesNetworkIdentity ofSelected, done := true }
  broken := { facts := [(eapIs akaChallenge, true), (byMethod eapAkaPrime, true), (eapHas kdfOne, true), (snpnMode, false), (byMethod fiveGAka, false), (movedWhileConnected, false)], deed := usesNetworkIdentity ofSelected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesIdentityOfNetwork.watch : Watch usesIdentityOfNetwork where read := commonAbout (usesIdentityOfNetworkCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The same, and the identities that are not used. -/
def usesNoOtherIdentityCases : List StepCase :=
  identityFor.flatMap (fun (so, no) =>
  [(so, no ++ [movedWhileConnected], [usesNetworkIdentity ofBroadcast, usesNetworkIdentity ofGuti5g, usesNetworkIdentity ofGuti4g]),
   (so ++ [movedWhileConnected], no ++ [sharedCell], [usesNetworkIdentity ofSelected, usesNetworkIdentity ofGuti5g, usesNetworkIdentity ofGuti4g]),
   (so ++ [movedWhileConnected, sharedCell, hasValidGuti], no, [usesNetworkIdentity ofSelected, usesNetworkIdentity ofBroadcast, usesNetworkIdentity ofGuti4g])]) ++
  [([eapIs akaChallenge, byMethod eapAkaPrime, eapHas kdfOne, movedWhileConnected, sharedCell, hasValid4gGuti], [snpnMode, hasValidGuti, byMethod fiveGAka], [usesNetworkIdentity ofSelected, usesNetworkIdentity ofBroadcast, usesNetworkIdentity ofGuti5g]),
   ([byMethod fiveGAka, challengeAccepted, movedWhileConnected, sharedCell, hasValid4gGuti], [hasValidGuti], [usesNetworkIdentity ofSelected, usesNetworkIdentity ofBroadcast, usesNetworkIdentity ofGuti5g]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, eapHas kdfOne, snpnMode], [byMethod fiveGAka], [usesNetworkIdentity ofBroadcast, usesNetworkIdentity ofGuti5g, usesNetworkIdentity ofGuti4g])]

/-- The UE uses none of the other identities. -/
abbrev usesNoOtherIdentity : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.2"⟩, ⟨"24.501", "5.4.1.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesNoOtherIdentityCases
  demands x := x.done = false
  respected := { facts := [(eapIs akaChallenge, true), (byMethod eapAkaPrime, true), (eapHas kdfOne, true), (snpnMode, false), (byMethod fiveGAka, false), (movedWhileConnected, false)], deed := usesNetworkIdentity ofBroadcast, done := false }
  broken := { facts := [(eapIs akaChallenge, true), (byMethod eapAkaPrime, true), (eapHas kdfOne, true), (snpnMode, false), (byMethod fiveGAka, false), (movedWhileConnected, false)], deed := usesNetworkIdentity ofBroadcast, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesNoOtherIdentity.watch : Watch usesNoOtherIdentity where read := commonAbout (usesNoOtherIdentityCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-! ## The answer -/

/-- What the UE finds, and the answer. When several faults are found, the text does not say which cause is given. -/
def answersChallengeCases : List StepCase :=
  [([byMethod fiveGAka, challengeAccepted, hasUsim], [eapIs eapRequest], [comesToSend authenticationResponseName]),
   ([byMethod fiveGAka, challengeRefused, hasUsim], [eapIs eapRequest], [comesToSend authenticationFailureName]),
   ([byMethod fiveGAka, finds macFailure], [finds non5gBit, finds ksiInUse, finds sqnFailure], [telling (comesToSend authenticationFailureName) (causeValue 20)]),
   ([byMethod fiveGAka, finds non5gBit], [finds macFailure, finds ksiInUse, finds sqnFailure], [telling (comesToSend authenticationFailureName) (causeValue 26)]),
   ([byMethod fiveGAka, finds ksiInUse], [finds macFailure, finds non5gBit, finds sqnFailure], [telling (comesToSend authenticationFailureName) (causeValue 71)]),
   ([byMethod fiveGAka, finds sqnFailure], [finds macFailure, finds non5gBit, finds ksiInUse], [telling (comesToSend authenticationFailureName) (causeValue 21)]),
   ([eapIs eapRequest], [finds ksiInUse, byMethod fiveGAka], [telling (comesToSend authenticationResponseName) eapResponse]),
   ([eapIs eapRequest, finds ksiInUse], [byMethod fiveGAka], [telling (comesToSend authenticationFailureName) (causeValue 71)])]

/-- The UE responds to an AUTHENTICATION REQUEST. In 5G AKA: with an AUTHENTICATION RESPONSE, or if it has to reject the challenge with an AUTHENTICATION FAILURE, with 5GMM cause #20 for an invalid MAC code, #26 for a separation bit set to 0, #71 for an ngKSI already in use, #21 for a sequence number out of range. In the EAP based procedure: with an AUTHENTICATION RESPONSE that has the EAP-response message, or with an AUTHENTICATION FAILURE with #71 if the ngKSI is already in use. -/
abbrev answersChallenge : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.1"⟩, ⟨"24.501", "5.4.1.2.4.3"⟩, ⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.3"⟩, ⟨"24.501", "5.4.1.3.6"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE", "W-AGF", "5G-RG"]
  applies x := x.inCase answersChallengeCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true), (challengeAccepted, true), (hasUsim, true), (eapIs eapRequest, false)], deed := comesToSend authenticationResponseName, done := true }
  broken := { facts := [(byMethod fiveGAka, true), (challengeAccepted, true), (hasUsim, true), (eapIs eapRequest, false)], deed := comesToSend authenticationResponseName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersChallenge.watch : Watch answersChallenge where read := commonAbout (answersChallengeCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The EAP-request, what the UE finds, and the EAP-response. -/
def answersInEapCases : List StepCase :=
  [([eapIs akaChallenge, byMethod eapAkaPrime, challengeAccepted, hasUsim], [], [telling (comesToSend authenticationResponseName) challengeResponse]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, hasUsim, challengeRefused, finds snnFailure], [finds ksiInUse], [telling (comesToSend authenticationResponseName) authenticationRefusal]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, hasUsim, challengeRefused, finds autnRefused], [finds ksiInUse], [telling (comesToSend authenticationResponseName) authenticationRefusal]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, hasUsim, challengeRefused, finds sqnFailure], [finds ksiInUse, finds snnFailure, finds autnRefused], [telling (comesToSend authenticationResponseName) synchronizationFailure]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, hasUsim, challengeRefused, finds otherEapError], [finds ksiInUse, finds snnFailure, finds autnRefused, finds sqnFailure], [telling (comesToSend authenticationResponseName) clientError]),
   ([eapIs akaChallenge, byMethod eapAkaPrime], [hasUsim, finds ksiInUse], [telling (comesToSend authenticationResponseName) clientError]),
   ([eapIs akaNotification, byMethod eapAkaPrime], [finds ksiInUse], [telling (comesToSend authenticationResponseName) akaNotificationResponse]),
   ([eapIs identityOfEap], [finds ksiInUse, actsForN5gc, actsForAun3], [telling (comesToSend authenticationResponseName) identityResponseOfEap, performs identityInEap]),
   ([eapIs identityOfAka], [eapHas permanentReq, finds ksiInUse, actsForN5gc, actsForAun3], [telling (comesToSend authenticationResponseName) identityResponseOfAka, performs identityInEap]),
   ([eapIs identityOfAka, eapHas permanentReq], [finds ksiInUse, actsForN5gc, actsForAun3], [telling (comesToSend authenticationResponseName) unableToProcess])]

/-- With EAP-AKA': the UE sends an EAP-response/AKA'-challenge message, once the ME has created the keys and the partial context if it generates a new KAUSF. If the SNN check fails or it does not accept AUTN, it sends an EAP-response/AKA'-authentication-reject message; if the sequence number is not correct, an EAP-response/AKA'-synchronization-failure message; for another error, or without a USIM, an EAP-response/AKA'-client-error message. It answers a notification with an EAP-response/AKA'-notification message, an EAP-Request/Identity with an EAP-Response/Identity, an EAP-Request/AKA'-Identity with an EAP-Response/AKA'-Identity, both with the requested identity; but if this has AT_PERMANENT_REQ, it answers with a client error with the code "unable to process packet". -/
abbrev answersInEap : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.3"⟩, ⟨"24.501", "5.4.1.2.2.4"⟩, ⟨"24.501", "5.4.1.2.2.6"⟩, ⟨"24.501", "5.4.1.2.2.6B"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase answersInEapCases
  demands x := x.done = true
  respected := { facts := [(eapIs akaChallenge, true), (byMethod eapAkaPrime, true), (challengeAccepted, true), (hasUsim, true)], deed := telling (comesToSend authenticationResponseName) challengeResponse, done := true }
  broken := { facts := [(eapIs akaChallenge, true), (byMethod eapAkaPrime, true), (challengeAccepted, true), (hasUsim, true)], deed := telling (comesToSend authenticationResponseName) challengeResponse, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersInEap.watch : Watch answersInEap where read := commonAbout (answersInEapCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- What the UE finds, and what it does not send. -/
def answersChallengeOnlySoCases : List StepCase :=
  [([byMethod fiveGAka, challengeAccepted], [challengeRefused], [comesToSend authenticationFailureName]),
   ([byMethod fiveGAka, challengeRefused], [challengeAccepted], [comesToSend authenticationResponseName]),
   ([byMethod fiveGAka], [hasUsim], [comesToSend authenticationResponseName]),
   ([byMethod fiveGAka, finds macFailure], [finds non5gBit, finds ksiInUse, finds sqnFailure], [telling (comesToSend authenticationFailureName) (causeValue 26), telling (comesToSend authenticationFailureName) (causeValue 71), telling (comesToSend authenticationFailureName) (causeValue 21)]),
   ([byMethod fiveGAka, finds non5gBit], [finds macFailure, finds ksiInUse, finds sqnFailure], [telling (comesToSend authenticationFailureName) (causeValue 20), telling (comesToSend authenticationFailureName) (causeValue 71), telling (comesToSend authenticationFailureName) (causeValue 21)]),
   ([byMethod fiveGAka, finds ksiInUse], [finds macFailure, finds non5gBit, finds sqnFailure], [telling (comesToSend authenticationFailureName) (causeValue 20), telling (comesToSend authenticationFailureName) (causeValue 26), telling (comesToSend authenticationFailureName) (causeValue 21)]),
   ([byMethod fiveGAka, finds sqnFailure], [finds macFailure, finds non5gBit, finds ksiInUse], [telling (comesToSend authenticationFailureName) (causeValue 20), telling (comesToSend authenticationFailureName) (causeValue 26), telling (comesToSend authenticationFailureName) (causeValue 71)]),
   ([eapIs eapRequest], [finds ksiInUse, byMethod fiveGAka], [comesToSend authenticationFailureName]),
   ([eapIs eapRequest, finds ksiInUse], [byMethod fiveGAka], [comesToSend authenticationResponseName]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, challengeAccepted, hasUsim], [challengeRefused], [telling (comesToSend authenticationResponseName) authenticationRefusal, telling (comesToSend authenticationResponseName) synchronizationFailure, telling (comesToSend authenticationResponseName) clientError]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, challengeRefused], [challengeAccepted], [telling (comesToSend authenticationResponseName) challengeResponse]),
   ([eapIs akaChallenge, byMethod eapAkaPrime], [hasUsim], [telling (comesToSend authenticationResponseName) challengeResponse]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, hasUsim, finds snnFailure], [], [telling (comesToSend authenticationResponseName) synchronizationFailure, telling (comesToSend authenticationResponseName) clientError]),
   ([eapIs identityOfAka, eapHas permanentReq], [actsForN5gc, actsForAun3], [telling (comesToSend authenticationResponseName) identityResponseOfAka])]

/-- The UE proceeds with a challenge of 5G AKA or EAP-AKA' only if a USIM is present. It sends no positive response to a challenge that it does not accept, no failure for one that it accepts, no other cause than the fault it found, and no AUTHENTICATION FAILURE in the EAP based procedure unless the ngKSI is already in use. -/
abbrev answersChallengeOnlySo : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.1"⟩, ⟨"24.501", "5.4.1.2.2.3"⟩, ⟨"24.501", "5.4.1.2.2.4"⟩, ⟨"24.501", "5.4.1.2.2.6B"⟩, ⟨"24.501", "5.4.1.2.4.3"⟩, ⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.1"⟩, ⟨"24.501", "5.4.1.3.3"⟩, ⟨"24.501", "5.4.1.3.6"⟩]
  strength := .must
  actors := ["UE", "ME", "W-AGF", "5G-RG"]
  applies x := x.inCase answersChallengeOnlySoCases
  demands x := x.done = false
  respected := { facts := [(byMethod fiveGAka, true), (challengeAccepted, true), (challengeRefused, false)], deed := comesToSend authenticationFailureName, done := false }
  broken := { facts := [(byMethod fiveGAka, true), (challengeAccepted, true), (challengeRefused, false)], deed := comesToSend authenticationFailureName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersChallengeOnlySo.watch : Watch answersChallengeOnlySo where read := commonAbout (answersChallengeOnlySoCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-! ## The keys -/

/-- The challenge, and the keys. -/
def derivesKeysCases : List StepCase :=
  [([byMethod fiveGAka, challengeAccepted], [sameRand], [generates ckAndIk, generates resAndResStar, generates newKausf, generates newKseaf, generates newKamf, stores kamfInContext]),
   ([eapIs akaChallenge, byMethod eapAkaPrime, challengeAccepted], [], [generates ckAndIk, generates resOnly, generates ckIkPrime])] ++
  byMsk.flatMap (fun (so, no) =>
  [(so ++ [yieldsKeys], no, [generates msk])]) ++
  byEmsk.flatMap (fun (so, no) =>
  [(so ++ [yieldsKeys], no, [generates emsk])])

/-- Upon a successful challenge of 5G AKA, the USIM computes CK, IK and RES, and the ME generates RES*, the new KAUSF, KSEAF and KAMF, and stores the KAMF in a new 5G NAS security context in its volatile memory. Upon a successful challenge of EAP-AKA', the USIM derives CK and IK and computes RES, and the ME derives CK' and IK'. In the EAP based procedure, the ME generates MSK if the credentials used contain an indication to use MSK, otherwise EMSK. -/
abbrev derivesKeys : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.1"⟩, ⟨"24.501", "5.4.1.2.2.3"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.1"⟩, ⟨"24.501", "5.4.1.3.3"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase derivesKeysCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true), (challengeAccepted, true), (sameRand, false)], deed := generates ckAndIk, done := true }
  broken := { facts := [(byMethod fiveGAka, true), (challengeAccepted, true), (sameRand, false)], deed := generates ckAndIk, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesKeys.watch : Watch derivesKeys where read := commonAbout (derivesKeysCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The keys that are not generated. -/
def derivesNoOtherKeysCases : List StepCase :=
  byMsk.flatMap (fun (so, no) =>
  [(so ++ [yieldsKeys], no, [generates emsk, generatesFrom newKausf emsk])]) ++
  byEmsk.flatMap (fun (so, no) =>
  [(so ++ [yieldsKeys], no, [generates msk, generatesFrom newKausf msk])])

/-- The ME does not generate EMSK when it has to generate MSK, nor MSK when it has to generate EMSK, and generates no KAUSF from the other one. -/
abbrev derivesNoOtherKeys : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.1"⟩, ⟨"24.501", "5.4.1.2.2.3"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase derivesNoOtherKeysCases
  demands x := x.done = false
  respected := { facts := [(byMethod eapAkaPrime, true), (snpnMode, true), (mskIn usimCredentials, true), (yieldsKeys, true), (byMethod eapTls, false), (byMethod otherMethod, false)], deed := generates emsk, done := false }
  broken := { facts := [(byMethod eapAkaPrime, true), (snpnMode, true), (mskIn usimCredentials, true), (yieldsKeys, true), (byMethod eapTls, false), (byMethod otherMethod, false)], deed := generates emsk, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesNoOtherKeys.watch : Watch derivesNoOtherKeys where read := commonAbout (derivesNoOtherKeysCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The key from which it is generated. -/
def mayDeriveKausfEarlyCases : List StepCase :=
  byMsk.flatMap (fun (so, no) =>
  [(so ++ [yieldsKeys], no, [generatesFrom newKausf msk])]) ++
  byEmsk.flatMap (fun (so, no) =>
  [(so ++ [yieldsKeys], no, [generatesFrom newKausf emsk])])

/-- When the EAP-request message results in the generation of MSK or EMSK, the ME may generate a new KAUSF from it before it receives the EAP-success message. -/
abbrev mayDeriveKausfEarly : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.3"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩]
  strength := .may
  actors := ["UE", "ME"]
  applies x := x.inCase mayDeriveKausfEarlyCases
  demands x := x.done = true
  respected := { facts := [(byMethod eapAkaPrime, true), (snpnMode, true), (mskIn usimCredentials, true), (yieldsKeys, true), (byMethod eapTls, false), (byMethod otherMethod, false)], deed := generatesFrom newKausf msk, done := true }
  broken := { facts := [(byMethod eapAkaPrime, true), (snpnMode, true), (mskIn usimCredentials, true), (yieldsKeys, true), (byMethod eapTls, false), (byMethod otherMethod, false)], deed := generatesFrom newKausf msk, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDeriveKausfEarly.watch : Watch mayDeriveKausfEarly where read := commonAbout (mayDeriveKausfEarlyCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The method, and what follows from the new KAUSF. -/
def completesEarlyKeysCases : List StepCase :=
  [([byMethod eapAkaPrime, yieldsKeys, generatesEarly], [byMethod fiveGAka], [generatesFrom newKseaf newKausf, generatesFrom newKamf newKseaf, creates newPartialContext, stores kamfInContext]),
   ([byMethod eapTls, yieldsKeys, generatesEarly], [byMethod fiveGAka], [generatesFrom newKseaf newKausf, generatesFrom newKamf newKseaf, creates newPartialContext, stores kamfInContext]),
   ([byMethod otherMethod, yieldsKeys, generatesEarly], [byMethod fiveGAka], [generatesFrom newKseaf newKausf, generatesFrom newKamf newKseaf, creates newPartialContext, stores kamfInContext])]

/-- If the ME so generates a new KAUSF, it generates a new KSEAF from it and the KAMF from the ABBA received with the EAP-request message and the new KSEAF, creates a partial native 5G NAS security context identified by the ngKSI received with this message, and stores the KAMF in it. -/
abbrev completesEarlyKeys : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.3"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase completesEarlyKeysCases
  demands x := x.done = true
  respected := { facts := [(byMethod eapAkaPrime, true), (yieldsKeys, true), (generatesEarly, true), (byMethod fiveGAka, false)], deed := generatesFrom newKseaf newKausf, done := true }
  broken := { facts := [(byMethod eapAkaPrime, true), (yieldsKeys, true), (generatesEarly, true), (byMethod fiveGAka, false)], deed := generatesFrom newKseaf newKausf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completesEarlyKeys.watch : Watch completesEarlyKeys where read := commonAbout (completesEarlyKeysCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-! ## Timers, and the stored RAND -/

/-- What the UE finds, the timer, and what becomes of it. -/
def handlesTimersOfChallengeCases : List StepCase :=
  [([runs t3520], [], [stops t3520]),
   ([challengeRefused], [], [starts t3520]),
   ([challengeRefused, runs t3510], [], [stops t3510]),
   ([challengeRefused, runs t3517], [], [stops t3517]),
   ([challengeRefused, runs t3521], [], [stops t3521]),
   ([challengeAccepted, stoppedBefore t3510], [challengeRefused], [starts t3510]),
   ([challengeAccepted, stoppedBefore t3517], [challengeRefused], [starts t3517]),
   ([challengeAccepted, stoppedBefore t3521], [challengeRefused], [starts t3521]),
   ([byMethod fiveGAka, challengeAccepted], [sameRand], [stores randAndRes, starts t3516]),
   ([byMethod fiveGAka, challengeRefused], [], [deletes randAndRes]),
   ([byMethod fiveGAka, challengeRefused, runs t3516], [], [stops t3516])]

/-- Upon receipt of a new AUTHENTICATION REQUEST, the UE stops T3520 if it is running. When it finds the challenge wrong, or the device behind it fails to authenticate the network, it starts T3520 with its answer and stops T3510, T3517 and T3521 if they are running. When it accepts a challenge, it starts again those of them that it had stopped at the first failed one. In 5G AKA, it stores the RAND with the RES* and starts T3516, unless the RAND is the stored one; with an AUTHENTICATION FAILURE, it deletes them and stops T3516 if it is running. -/
abbrev handlesTimersOfChallenge : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.4"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩, ⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.3"⟩, ⟨"24.501", "5.4.1.3.6"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE", "ME", "W-AGF", "5G-RG"]
  applies x := x.inCase handlesTimersOfChallengeCases
  demands x := x.done = true
  respected := { facts := [(runs t3520, true)], deed := stops t3520, done := true }
  broken := { facts := [(runs t3520, true)], deed := stops t3520, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesTimersOfChallenge.watch : Watch handlesTimersOfChallenge where read := commonAbout (handlesTimersOfChallengeCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The timer that is not started. -/
def startsTimerOnlySoCases : List StepCase :=
  [([challengeAccepted], [challengeRefused], [starts t3520]),
   ([byMethod fiveGAka, sameRand], [], [starts t3516])]

/-- The UE does not start T3520 for a challenge that it accepts, nor T3516 when the RAND is the stored one. -/
abbrev startsTimerOnlySo : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.2.4"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.3"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE", "ME", "W-AGF", "5G-RG"]
  applies x := x.inCase startsTimerOnlySoCases
  demands x := x.done = false
  respected := { facts := [(challengeAccepted, true), (challengeRefused, false)], deed := starts t3520, done := false }
  broken := { facts := [(challengeAccepted, true), (challengeRefused, false)], deed := starts t3520, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsTimerOnlySo.watch : Watch startsTimerOnlySo where read := commonAbout (startsTimerOnlySoCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The third failure, and what follows. -/
def abandonsAfterThreeCases : List StepCase :=
  [([thirdInARow, challengeRefused], [inEmergency], [performs rrcRelease, barsCell]),
   ([thirdInARow, challengeRefused, stoppedBefore t3510], [inEmergency], [starts t3510]),
   ([thirdInARow, challengeRefused, stoppedBefore t3517], [inEmergency], [starts t3517]),
   ([thirdInARow, challengeRefused, stoppedBefore t3521], [inEmergency], [starts t3521])]

/-- If three consecutive challenges fail, the second and third received while T3520 was running, and no emergency service is started or ongoing, the UE deems that the network has failed the authentication check: it requests RRC to locally release the RRC connection, treats the active cell as barred, and starts again the timers that it had stopped at the first failed challenge. -/
abbrev abandonsAfterThree : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abandonsAfterThreeCases
  demands x := x.done = true
  respected := { facts := [(thirdInARow, true), (challengeRefused, true), (inEmergency, false)], deed := performs rrcRelease, done := true }
  broken := { facts := [(thirdInARow, true), (challengeRefused, true), (inEmergency, false)], deed := performs rrcRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abandonsAfterThree.watch : Watch abandonsAfterThree where read := commonAbout (abandonsAfterThreeCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The first and the second failure. -/
def toleratesOneFailureCases : List StepCase :=
  [([challengeRefused], [thirdInARow], [performs rrcRelease, barsCell])]

/-- After a failed challenge that is not the third consecutive one, the UE does not yet deem that the network has failed the authentication check. -/
abbrev toleratesOneFailure : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase toleratesOneFailureCases
  demands x := x.done = false
  respected := { facts := [(challengeRefused, true), (thirdInARow, false)], deed := performs rrcRelease, done := false }
  broken := { facts := [(challengeRefused, true), (thirdInARow, false)], deed := performs rrcRelease, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def toleratesOneFailure.watch : Watch toleratesOneFailure where read := commonAbout (toleratesOneFailureCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-- The ongoing procedure for the fallback, and what follows. The same as `fallsBackToEutraCases`, but the text does not ask for the release of the N1 NAS signalling connection. -/
def fallsBackAfterRefusalCases : List StepCase :=
  [([byMethod fiveGAka, challengeRefused, during aFallbackService], [], [aborts serviceProcedure, stops t3517, performs resourceRelease, enters registeredState, performs eutraCellSelection]),
   ([byMethod fiveGAka, challengeRefused, during anUpdate, updateForFallback], [], [aborts registrationProcedure, stops t3510, performs updateResourceRelease, enters registeredState, performs eutraCellSelection]),
   ([byMethod fiveGAka, challengeRefused, during aFallbackService, foundEutra], [], [performs eutraProcedures]),
   ([byMethod fiveGAka, challengeRefused, during anUpdate, updateForFallback, foundEutra], [], [performs eutraProcedures]),
   ([byMethod fiveGAka, challengeRefused, during aFallbackService, nowInS1, singleRegistration], [], [disablesN1 .gpp]),
   ([byMethod fiveGAka, challengeRefused, during anUpdate, updateForFallback, nowInS1, singleRegistration], [], [disablesN1 .gpp])]

/-- If the UE rejects a challenge of 5G AKA during a service request for emergency services fallback, it aborts this procedure, stops T3517, locally releases the resources of the procedure, enters 5GMM-REGISTERED and attempts to select an E-UTRA cell; during a registration update for such a fallback, it does the same with this procedure and T3510. In a suitable E-UTRA cell, it proceeds with the EMM or 5GMM procedures; in single-registration mode, once in S1 mode, it disables the N1 mode capability for 3GPP access. -/
abbrev fallsBackAfterRefusal : Rule (Step (gets authenticationRequestName)) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallsBackAfterRefusalCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true), (challengeRefused, true), (during aFallbackService, true)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(byMethod fiveGAka, true), (challengeRefused, true), (during aFallbackService, true)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallsBackAfterRefusal.watch : Watch fallsBackAfterRefusal where read := commonAbout (fallsBackAfterRefusalCases.flatMap (·.2.2)) isUe (gets authenticationRequestName)

/-! ## The content of the answer -/

/-- The message, and what it has. -/
def fillsAnswerCases : List StepCase :=
  [([messageIs authenticationResponseName, byMethod fiveGAka], [], [givesIn resStarIe]),
   ([messageIs authenticationResponseName, byMethod fiveGAka, sameRand], [], [givesIn storedResStar]),
   ([messageIs authenticationResponseName], [byMethod fiveGAka], [givesEap eapResponse]),
   ([messageIs authenticationFailureName, failureIs 21, byMethod fiveGAka], [], [givesIn autsIe])]

/-- The AUTHENTICATION RESPONSE has the EAP-response message to the EAP-request received, or in 5G AKA the Authentication response parameter IE; if the RAND was the stored one, with the stored RES*. The AUTHENTICATION FAILURE with #21 has the Authentication failure parameter IE with AUTS. -/
abbrev fillsAnswer : Rule (Step sendsAuthenticationAnswer) where
  sources := [⟨"24.501", "5.4.1.2.4.3"⟩, ⟨"24.501", "5.4.1.3.3"⟩, ⟨"24.501", "5.4.1.3.6"⟩, ⟨"24.501", "8.2.2.2"⟩, ⟨"24.501", "8.2.2.3"⟩, ⟨"24.501", "8.2.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "W-AGF", "5G-RG"]
  applies x := x.inCase fillsAnswerCases
  demands x := x.done = true
  respected := { facts := [(messageIs authenticationResponseName, true), (byMethod fiveGAka, true)], deed := givesIn resStarIe, done := true }
  broken := { facts := [(messageIs authenticationResponseName, true), (byMethod fiveGAka, true)], deed := givesIn resStarIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsAnswer.watch : Watch fillsAnswer where read := commonAbout (fillsAnswerCases.flatMap (·.2.2)) isUe sendsAuthenticationAnswer

/-- The message, and what it has not. -/
def fillsAnswerOnlySoCases : List StepCase :=
  [([messageIs authenticationResponseName], [byMethod fiveGAka], [givesIn resStarIe]),
   ([messageIs authenticationResponseName, byMethod fiveGAka], [], [givesEap eapResponse]),
   ([messageIs authenticationFailureName], [failureIs 21], [givesIn autsIe]),
   ([messageIs authenticationFailureName], [byMethod fiveGAka], [givesIn autsIe]),
   ([messageIs authenticationResponseName, eapIs challengeResponse], [requestHadResultInd], [givesIn resultInd])]

/-- The Authentication response parameter IE is only in the response to a challenge of 5G AKA, the EAP message IE only in the response to an EAP-request, the Authentication failure parameter IE only with #21. AT_RESULT_IND is in the EAP-response/AKA'-challenge message only if it was in the challenge. -/
abbrev fillsAnswerOnlySo : Rule (Step sendsAuthenticationAnswer) where
  sources := [⟨"24.501", "5.4.1.2.2.3"⟩, ⟨"24.501", "8.2.2.2"⟩, ⟨"24.501", "8.2.2.3"⟩, ⟨"24.501", "8.2.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "W-AGF", "5G-RG"]
  applies x := x.inCase fillsAnswerOnlySoCases
  demands x := x.done = false
  respected := { facts := [(messageIs authenticationResponseName, true), (byMethod fiveGAka, false)], deed := givesIn resStarIe, done := false }
  broken := { facts := [(messageIs authenticationResponseName, true), (byMethod fiveGAka, false)], deed := givesIn resStarIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsAnswerOnlySo.watch : Watch fillsAnswerOnlySo where read := commonAbout (fillsAnswerOnlySoCases.flatMap (·.2.2)) isUe sendsAuthenticationAnswer

/-- The response to the challenge. -/
def mayEchoResultIndCases : List StepCase :=
  [([messageIs authenticationResponseName, eapIs challengeResponse, requestHadResultInd], [], [givesIn resultInd])]

/-- If the EAP-request/AKA'-challenge message contains AT_RESULT_IND, the UE may include it in the EAP-response/AKA'-challenge message. -/
abbrev mayEchoResultInd : Rule (Step sendsAuthenticationAnswer) where
  sources := [⟨"24.501", "5.4.1.2.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayEchoResultIndCases
  demands x := x.done = true
  respected := { facts := [(messageIs authenticationResponseName, true), (eapIs challengeResponse, true), (requestHadResultInd, true)], deed := givesIn resultInd, done := true }
  broken := { facts := [(messageIs authenticationResponseName, true), (eapIs challengeResponse, true), (requestHadResultInd, true)], deed := givesIn resultInd, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayEchoResultInd.watch : Watch mayEchoResultInd where read := commonAbout (mayEchoResultIndCases.flatMap (·.2.2)) isUe sendsAuthenticationAnswer

end FiveG.Nas
