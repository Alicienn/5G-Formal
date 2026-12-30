import FiveG.Nas.Subjects
import FiveG.Nas.AuthenticationServer
import FiveG.Nas.AuthenticationNetwork
import FiveG.Nas.AuthenticationReject
import FiveG.Nas.AuthenticationOutcome

/-! The subjects of the primary authentication and key agreement (24.501 5.4.1, 8.2.1 to 8.2.5): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## The nodes, and the EAP servers -/

/-- What an AUSF, an AAA server, an AMF, a UE and a UE with EAP-TTLS in an SNPN support; the authentication with EAP-AKA' in both servers, with and without AT_RESULT_IND, a wrong answer, and the EAP based identification; the keys of EAP-TLS. -/
def authenticationServerScenario : List Event :=
  let request (result : Bool) : Octets := eapAka 1 1 (atKdf 1 ++ atKdfInput snnExample ++ if result then atResultInd else [])
  let peer := [eapProcedure, akaProcedure, akaPrimePeer].map supports
  story 1000 "UE1" (know [isUe, snpnMode, usesTtls] ++ lack [registeredForOnboarding, registeringForOnboarding] ++ on declaresItself (peer ++ [supports tlsPeer, supports otherPeer, supports ttlsPeer, hasSpecificSupi]) [mskIn entryCredentials])
  ++ story 1100 "UE2" (know [isUe, snpnMode, usesTtls, registeredForOnboarding] ++ on declaresItself (peer ++ [hasSpecificSupi]) [mskIn defaultCredentials])
  ++ story 1200 "AMF1" (know [isNetwork] ++ on declaresItself [supports eapProcedure, supports akaProcedure, supports eapOverN12])
  ++ story 2000 "AUSF1" (know [isAusf, authenticatesN5gc, authenticatesAun3, snnIs snnExample]
    ++ on declaresItself [supports eapOverN12, supports deviceServerO, supports deviceServerZ, supports akaPrimeServer, supports tlsServer, supports otherServer, supports ttlsServer]
    ++ on (startsMethod eapIdentification) [sendsEap (eapOfType 1 1)] ++ ends
    ++ on (startsMethod eapAkaPrime) [sendsEap (request true)] ++ know [responseAccepted]
    ++ on (isGivenEapMessage (eapAka 2 1 atResultInd)) [generates emsk, generatesFrom kausf emsk, generatesFrom kseaf kausf, sendsEap (eapAka 1 12 (atNotification true))] [completes primaryAuthentication] ++ know [challengeSucceeded]
    ++ on (isGivenEapMessage (eapAka 2 12)) [sendsEap (eapMessage 3), completes primaryAuthentication] ++ ends)
  ++ story 3000 "AUSF2" (know [isAusf, snnIs snnExample]
    ++ on (startsMethod eapAkaPrime) [sendsEap (request true)] ++ lack [responseAccepted, challengeSucceeded]
    ++ on (isGivenEapMessage (eapAka 2 1)) [sendsEap (eapAka 1 12 (atNotification false))] [completes primaryAuthentication]
    ++ on (isGivenEapMessage (eapAka 2 12)) [sendsEap (eapMessage 4), completes primaryAuthentication] ++ ends
    ++ on (startsMethod eapAkaPrime) [sendsEap (request true)] ++ know [responseAccepted]
    ++ on (isGivenEapMessage (eapAka 2 1)) [generates emsk, generatesFrom kausf emsk, generatesFrom kseaf kausf, sendsEap (eapMessage 3), completes primaryAuthentication] ++ ends)
  ++ story 4000 "AAA1" (know [isAaaServer, snnIs snnExample]
    ++ on declaresItself [supports akaPrimeServer, supports tlsServer, supports otherServer, supports legacyServer]
    ++ on (startsMethod eapAkaPrime) [sendsEap (request false)] ++ know [responseAccepted]
    ++ on (isGivenEapMessage (eapAka 2 1)) [generates msk, sendsEap (eapMessage 3), completes primaryAuthentication] ++ ends
    ++ on (isGivenEapMessage (eapOfType 2 13)) [] ++ know [generatesKeys] ++ on (isGivenEapMessage (eapOfType 2 13)) [generates msk, sendsEap (eapMessage 3)] ++ ends)
def authenticationServerSubject : Subject where
  title := "NAS: primary authentication, what the nodes support and what an EAP server does"
  members := [⟨supportsAuthentication.watch⟩, ⟨maySupportMethods.watch⟩, ⟨holdsSpecificSupi.watch⟩, ⟨hasNoMskIndication.watch⟩, ⟨startsInEap.watch⟩,
    ⟨mayAskForResult.watch⟩, ⟨serverAnswers.watch⟩, ⟨serverAnswersOnlySo.watch⟩, ⟨serverGenerates.watch⟩]
  scenario := authenticationServerScenario
  together := Or.inr (by decide +kernel)

/-! ## The AMF -/

/-- An AMF that transports each kind of EAP message, for each identity of the UE and for devices, and one that runs 5G AKA: a valid answer, a wrong one, each AUTHENTICATION FAILURE, an emergency PDU session. -/
def authenticationNetworkScenario : List Event :=
  let register (type : Nat) (identity : Octets) := receives .gpp (registrationRequest type identity)
  let eap (o : Octets) : Octets := tlvE 0x78 o
  let tls := eapOfType 1 13; let aka := eapAka 1 1 (atKdf 1)
  let challenge (ksi : Nat) := sends .gpp (authenticationRequest ksi (challengeExample 1))
  story 1000 "AMF1" (know [isNetwork, intendsToSecure] ++ [(.cause, register 1 suciExample)]
    ++ on (isGivenEapMessage aka) [sends .gpp (authenticationRequest 1 (eap aka)), setsInfiniteTimer, starts t3560]
    ++ on (receives .gpp (authenticationResponse (eap (eapAka 2 1)))) [stops t3560, performs eapHandling]
    ++ on (isGivenEapMessage (eapMessage 3)) [sends .gpp (securityCommand 0x11 1 (eap (eapMessage 3) ++ tlv 0x38 [0, 0])), starts t3560] ++ ends)
  ++ story 2000 "AMF2" (know [isNetwork, servesAun3] ++ lack [intendsToSecure, aun3KeyHierarchy] ++ [(.cause, register 1 suciExample)]
    ++ on (isGivenEapMessage tls) [sends .gpp (authenticationRequest 1 (eap tls)), setsInfiniteTimer, starts t3560]
    ++ on (receives .gpp (authenticationResponse (eap (eapOfType 2 13)))) [stops t3560, performs eapHandling]
    ++ on (isGivenEapMessage (eapMessage 3)) [setsAun3Key masterSessionKey, sends .gpp (authenticationResult 1 (eapMessage 3) (tlv 0x38 [0, 0] ++ tlv 0x55 (List.replicate 64 1)))] [setsAun3Key kwagfKey] ++ ends)
  ++ story 2500 "AMF2K" (know [isNetwork, servesAun3, aun3KeyHierarchy] ++ lack [intendsToSecure] ++ [(.cause, register 1 suciExample)]
    ++ on (isGivenEapMessage tls) [sends .gpp (authenticationRequest 1 (eap tls)), setsInfiniteTimer, starts t3560]
    ++ on (receives .gpp (authenticationResponse (eap (eapOfType 2 13)))) [stops t3560, performs eapHandling]
    ++ on (isGivenEapMessage (eapMessage 3)) [setsAun3Key kwagfKey, sends .gpp (authenticationResult 1 (eapMessage 3) (tlv 0x38 [0, 0] ++ tlv 0x55 (List.replicate 34 1)))] [setsAun3Key masterSessionKey] ++ ends)
  ++ story 3000 "AMF3" (know [isNetwork] ++ [(.cause, register 1 gutiExample)]
    ++ on (isGivenEapMessage tls) [sends .gpp (authenticationRequest 1 (eap tls)), setsInfiniteTimer, starts t3560]
    ++ on (receives .gpp (authenticationResponse (eap (eapOfType 2 13)))) [stops t3560, performs eapHandling]
    ++ on (isGivenEapMessage (eapMessage 4)) [sends .gpp (authenticationResult 1 (eapMessage 4)), sends .gpp (identityRequest 1), starts t3570]
    ++ know [authenticationFailed]
    ++ on (receives .gpp (identityResponse suciExample)) [stops t3570]
    ++ on (isGivenEapMessage tls) [sends .gpp (authenticationRequest 1 (eap tls)), setsInfiniteTimer, starts t3560] ++ know [restartedWithSuci]
    ++ on (receives .gpp (authenticationResponse (eap (eapOfType 2 13)))) [stops t3560, performs eapHandling]
    ++ on (isGivenEapMessage (eapMessage 4)) [sends .gpp (authenticationReject (eap (eapMessage 4)))] ++ ends)
  ++ story 4000 "AMF4" (know [isNetwork, allowsWithoutIdentity] ++ [(.cause, register 4 suciExample)]
    ++ on (isGivenEapMessage tls) [sends .gpp (authenticationRequest 1 (eap tls)), setsInfiniteTimer, starts t3560]
    ++ on (receives .gpp (authenticationResponse (eap (eapOfType 2 13)))) [stops t3560, performs eapHandling]
    ++ on (isGivenEapMessage (eapMessage 4)) [performs eapInResponse] ++ ends)
  ++ story 5000 "AMF5" (know [isNetwork, nativeKsiIs 2, answerValid] ++ [(.cause, register 1 suciExample)]
    ++ on (isToInitiate primaryAuthentication) [challenge 1, starts t3560]
    ++ on (receives .gpp (authenticationResponse resStarExample)) [stops t3560, performs resStarCheck, creates newPartialContext, stores kamfInContext, sends .gpp (securityCommand 0x11 1), starts t3560] ++ ends)
  ++ story 6000 "AMF6" (know [isNetwork] ++ lack [answerValid] ++ [(.cause, register 1 gutiExample)]
    ++ on (isToInitiate primaryAuthentication) [challenge 1, starts t3560]
    ++ on (receives .gpp (authenticationResponse resStarExample)) [stops t3560, performs resStarCheck, performs unchangedContexts, sends .gpp (identityRequest 1), starts t3570] ++ know [authenticationFailed]
    ++ on (receives .gpp (identityResponse suciExample)) [stops t3570, performs mappingCheck, challenge 1, starts t3560] ++ know [restartedWithSuci]
    ++ on (receives .gpp (authenticationResponse resStarExample)) [stops t3560, performs resStarCheck, performs unchangedContexts, sends .gpp (authenticationReject)] ++ ends)
  ++ story 7000 "AMF7" (know [isNetwork, allowsWithoutIdentity] ++ lack [answerValid] ++ [(.cause, register 4 suciExample)]
    ++ on (isToInitiate primaryAuthentication) [challenge 1, starts t3560]
    ++ on (receives .gpp (authenticationResponse resStarExample)) [stops t3560, performs resStarCheck, performs unchangedContexts, continues specificProcedureName] ++ ends)
  ++ story 8000 "AMF8" (know [isNetwork, connected .gpp]
    ++ on (isToInitiate primaryAuthentication) [challenge 1, starts t3560]
    ++ on (receives .gpp (authenticationFailure 71)) [stops t3560, performs newKsiSelection, challenge 2, starts t3560]
    ++ on (receives .gpp (authenticationFailure 71)) [stops t3560, sends .gpp (authenticationReject)] ++ ends
    ++ on (isToInitiate primaryAuthentication) [challenge 1, starts t3560]
    ++ on (receives .gpp (authenticationFailure 21 autsExample)) [stops t3560, performs resynchronisation, performs newParameters]
    ++ on (resynchronised) [sends .gpp (authenticationRequest 1 (challengeExample 2)), starts t3560] ++ ends
    ++ on (isToInitiate primaryAuthentication) [challenge 1, starts t3560]
    ++ on (receives .gpp (authenticationFailure 20)) [stops t3560, sends .gpp (identityRequest 1), starts t3570]
    ++ on (receives .gpp (identityResponse suciExample)) [stops t3570] ++ know [mappingWrong]
    ++ on (mappingChecked) [sends .gpp (authenticationRequest 1 (challengeExample 3)), starts t3560] ++ ends)
  ++ story 9000 "AMF9" (know [isNetwork] ++ lack [mappingWrong] ++ on (mappingChecked) [sends .gpp (authenticationReject)] ++ ends)
  ++ story 10000 "AMF10" (know [isNetwork, sparesEmergency, establishingEmergency]
    ++ on (isToInitiate primaryAuthentication) [challenge 1, starts t3560]
    ++ on (receives .gpp (authenticationFailure 20)) [stops t3560, sends .gpp (securityCommand 0x00 0), starts t3560, tellsSmfReleaseOfOthers, considersEmergency] ++ ends)
  ++ story 11000 "AMF11" (know [isNetwork, sparesEmergency, establishingEmergency, establishingSession]
    ++ on (isToInitiate primaryAuthentication) [challenge 1, starts t3560]
    ++ on (receives .gpp (authenticationFailure 26)) [stops t3560, aborts primaryAuthentication, uses currentContext, considersEmergency] [tellsSmfReleaseOfOthers] ++ know [releaseHeldBack]
    ++ on (establishmentCompleted) [tellsSmfReleaseOfOthers] ++ ends)
def authenticationNetworkSubject : Subject where
  title := "NAS: primary authentication, what the AMF does"
  members := [⟨transportsEap.watch⟩, ⟨transportsEapOnlySo.watch⟩, ⟨shouldTransportFailure.watch⟩, ⟨mayTransportFailureOtherwise.watch⟩, ⟨fillsAuthentication.watch⟩,
    ⟨fillsAuthenticationOnlySo.watch⟩, ⟨selectsAnotherKsi.watch⟩, ⟨handlesResponse.watch⟩, ⟨shouldRefuseResponse.watch⟩, ⟨mayContinueForEmergency.watch⟩,
    ⟨shouldRestartWithSuci.watch⟩, ⟨mayCheckMapping.watch⟩, ⟨mayAuthenticateAnyTime.watch⟩, ⟨handlesFailure.watch⟩, ⟨mayAnswerFailure.watch⟩,
    ⟨maySpareEmergency.watch⟩, ⟨releasesOthersInFailure.watch⟩, ⟨waitsToReleaseOthers.watch⟩, ⟨shouldFollowMapping.watch⟩, ⟨authenticatesAfterSynchronisation.watch⟩]
  scenario := authenticationNetworkScenario
  together := Or.inr (by decide +kernel)

/-! ## The UE and the challenge -/

/-- UEs with 5G AKA: a challenge accepted, repeated, wrong in each way, three wrong ones, during the fallback for emergency services; with EAP-AKA' and each of its messages; with EAP-TLS and MSK or EMSK; gateways of an N5GC and an AUN3 device. -/
def authenticationUeScenario : List Event :=
  let eap (o : Octets) : Octets := tlvE 0x78 o
  let asked (o : Octets) : Act := receives .gpp (authenticationRequest 1 (eap o))
  let answer (o : Octets) : Act := sends .gpp (authenticationResponse (eap o))
  let challenge (n : UInt8) : Act := receives .gpp (authenticationRequest 1 (challengeExample n))
  let accepted : List Act := [performs challengeCheck, performs ngKsiCheck, passesToUsim randAndAutn, generates ckAndIk, generates resAndResStar, generates newKausf, generates newKseaf, generates newKamf, stores kamfInContext]
  let refusal (n : Nat) (ies : Octets := []) : List Act := [performs challengeCheck, performs ngKsiCheck, passesToUsim randAndAutn, sends .gpp (authenticationFailure n ies), starts t3520, deletes randAndRes]
  let aka := eapAka 1 1 (atKdf 1 ++ atResultInd)
  let checks : List Act := [performs usimCheck, performs kdfCheck, performs snnCheck, performs eapHandling]
  let ids := [ofSelected, ofBroadcast, ofGuti5g, ofGuti4g]
  let network (x : String) : List Act := [usesNetworkIdentity x]
  let notNetwork (x : String) : List Act := (ids.filter (· != x)).map usesNetworkIdentity
  story 1000 "UE1" (know [isUe] ++ lack [snpnMode, registeredForOnboarding, registeringForOnboarding]
    ++ [(.deed, sends .gpp (registrationRequest 1 suciExample)), (.deed, starts t3510)] ++ know [finds macFailure]
    ++ on (challenge 1) (refusal 20 ++ [stops t3510]) [performs rrcRelease, barsCell] ++ lack [finds macFailure] ++ know [finds sqnFailure]
    ++ on (challenge 2) (stops t3520 :: refusal 21 autsExample) [performs rrcRelease, barsCell] ++ lack [finds sqnFailure]
    ++ on (challenge 3) (stops t3520 :: accepted ++ network ofSelected ++ [sends .gpp (authenticationResponse resStarExample), stores randAndRes, starts t3516, starts t3510]) (notNetwork ofSelected ++ [starts t3520])
    ++ on (challenge 3) ([performs challengeCheck, performs ngKsiCheck] ++ network ofSelected ++ [sends .gpp (authenticationResponse resStarExample)]) (notNetwork ofSelected ++ [passesToUsim randAndAutn, starts t3516, starts t3520]) ++ ends)
  ++ story 2000 "UE2" (know [isUe, finds non5gBit] ++ [(.deed, sends .gpp (registrationRequest 1 suciExample)), (.deed, starts t3510)]
    ++ on (challenge 1) (refusal 26 ++ [stops t3510]) [performs rrcRelease, barsCell]
    ++ on (challenge 2) (stops t3520 :: refusal 26) [performs rrcRelease, barsCell]
    ++ on (challenge 3) (stops t3520 :: refusal 26 ++ [performs rrcRelease, barsCell, starts t3510]) ++ ends)
  ++ story 3000 "UE3" (know [isUe, finds ksiInUse, foundEutra, nowInS1, singleRegistration, emergencyOngoing] ++ [(.deed, sends .gpp (serviceRequest 4)), (.deed, starts t3517)]
    ++ on (challenge 1) (refusal 71 ++ [stops t3517, aborts serviceProcedure, performs resourceRelease, enters registeredState, performs eutraCellSelection, performs eutraProcedures, disablesN1 .gpp]) [performs rrcRelease, barsCell] ++ ends)
  ++ story 4000 "UE4" (know [isUe, movedWhileConnected] ++ lack [snpnMode, mskIn usimCredentials, sharedCell]
    ++ on (asked (eapOfType 1 1)) [performs eapHandling, performs identityInEap, answer (eapOfType 2 1)]
    ++ on (asked (eapAka 1 5)) [performs eapHandling, performs identityInEap, answer (eapAka 2 5)]
    ++ on (asked (eapAka 1 5 atPermanentReq)) [performs eapHandling, answer (eapAka 2 14 atUnableToProcess)]
    ++ know [generatesEarly]
    ++ on (asked aka) (checks ++ network ofBroadcast ++ [performs rfcHandling, generates resOnly, generates ckAndIk, generates ckIkPrime, generates emsk, generatesFrom newKausf emsk, generatesFrom newKseaf newKausf, generatesFrom newKamf newKseaf, creates newPartialContext, stores kamfInContext, answer (eapAka 2 1 atResultInd)]) (notNetwork ofBroadcast ++ [generates msk, generatesFrom newKausf msk, starts t3520])
    ++ on (asked (eapAka 1 12 (atNotification true))) [performs eapHandling, answer (eapAka 2 12)]
    ++ know [duplicateEap] ++ on (asked (eapAka 1 12 (atNotification true))) [performs duplicateHandling, answer (eapAka 2 12)] ++ ends)
  ++ story 5000 "UE5" (know [isUe, snpnMode, sharedCell, finds snnFailure]
    ++ on (asked aka) (checks ++ network ofSelected ++ [answer (eapAka 2 2), starts t3520]) (notNetwork ofSelected) ++ lack [finds snnFailure] ++ know [finds sqnFailure]
    ++ on (asked aka) (checks ++ network ofSelected ++ [performs rfcHandling, stops t3520, answer (eapAka 2 4), starts t3520]) (notNetwork ofSelected) ++ ends)
  ++ story 6000 "UE6" (know [isUe] ++ lack [hasUsim] ++ on (asked (eapAka 1 1 (atKdf 2))) [performs usimCheck, performs kdfCheck, performs incorrectAutnHandling, performs eapHandling, answer (eapAka 2 14), starts t3520] ++ ends)
  ++ story 7000 "UE7" (know [isUe, snpnMode, mskIn entryCredentials, usesTtls, generatesKeys] ++ lack [inOnboarding, registeredForOnboarding, registeringForOnboarding]
    ++ on (asked (eapOfType 1 21)) [performs eapHandling, performs annexU, generates msk, generatesFrom newKausf msk, answer (eapOfType 2 21)] [generates emsk, generatesFrom newKausf emsk] ++ ends)
  ++ story 8000 "WAGF1" (know [isUe, actsForN5gc] ++ on (asked (eapOfType 1 13)) [passesToDevice anEapMessage, answer (eapOfType 2 13)] [passesToDevice ngKsi, passesToDevice theAbba] ++ ends)
  ++ story 9000 "RG1" (know [isUe, actsForAun3, finds serverRefused] ++ on (asked (eapOfType 1 13)) [passesToDevice anEapMessage, answer (eapOfType 2 13), starts t3520] [passesToDevice ngKsi, passesToDevice theAbba] ++ ends)
def authenticationUeSubject : Subject where
  title := "NAS: primary authentication, what the UE does with a challenge"
  members := [⟨checksChallenge.watch⟩, ⟨handlesRequest.watch⟩, ⟨keepsFromUsimOrDevice.watch⟩, ⟨usesIdentityOfNetwork.watch⟩, ⟨usesNoOtherIdentity.watch⟩,
    ⟨answersChallenge.watch⟩, ⟨answersInEap.watch⟩, ⟨answersChallengeOnlySo.watch⟩, ⟨derivesKeys.watch⟩, ⟨derivesNoOtherKeys.watch⟩,
    ⟨mayDeriveKausfEarly.watch⟩, ⟨completesEarlyKeys.watch⟩, ⟨handlesTimersOfChallenge.watch⟩, ⟨startsTimerOnlySo.watch⟩, ⟨abandonsAfterThree.watch⟩,
    ⟨toleratesOneFailure.watch⟩, ⟨fallsBackAfterRefusal.watch⟩, ⟨fillsAnswer.watch⟩, ⟨fillsAnswerOnlySo.watch⟩, ⟨mayEchoResultInd.watch⟩]
  scenario := authenticationUeScenario
  together := Or.inr (by decide +kernel)

/-! ## The outcome in the UE -/

/-- EAP-success and EAP-failure messages for a UE and for gateways; the end of T3516 and T3520, with and without an emergency PDU session; a SECURITY MODE COMMAND during T3520; a change of the TAI. -/
def authenticationOutcomeScenario : List Event :=
  let eap (o : Octets) : Octets := tlvE 0x78 o
  let asked (o : Octets) : Act := receives .gpp (authenticationRequest 1 (eap o))
  let renewed : List Act := [deletes kausf, deletes kseaf, considersNewValid kausf, considersNewValid kseaf, resets sorCounter, resets upuCounter, stores kausf, stores kseaf, stores sorCounter, stores upuCounter, performs eapHandling, completes primaryAuthentication]
  let success (ies : Octets := []) : Act := receives .gpp (authenticationResult 1 (eapMessage 3) (tlv 0x38 [0, 0] ++ ies))
  let failure : Act := receives .gpp (authenticationResult 1 (eapMessage 4))
  let challenge : Act := receives .gpp (authenticationRequest 1 (challengeExample 1))
  let refuse : List (Saying × Act) := [(.deed, sends .gpp (registrationRequest 1 suciExample)), (.deed, starts t3510)] ++ know [finds macFailure] ++ on challenge [stops t3510, sends .gpp (authenticationFailure 20), starts t3520]
  story 1000 "UE1" (know [isUe, generatesKeys, hasNewKeys] ++ lack [snpnMode] ++ on (asked (eapOfType 1 13)) [sends .gpp (authenticationResponse (eap (eapOfType 2 13)))]
    ++ on verifiesContainer [] [performs verificationTooEarly]
    ++ on success renewed [creates newPartialContext, generatesFrom newKausf msk] ++ ends)
  ++ story 2000 "UE2" (know [isUe, snpnMode, mskIn usimCredentials] ++ on (asked (eapAka 1 1 (atKdf 1))) [sends .gpp (authenticationResponse (eap (eapAka 2 1)))]
    ++ on success (renewed ++ [generatesFrom newKausf msk, generatesFrom newKseaf newKausf, generatesFrom newKamf newKseaf, creates newPartialContext, stores kamfInContext]) [generatesFrom newKausf emsk] ++ ends)
  ++ story 3000 "UE3" (know [isUe, hasNewKeys] ++ on (asked (eapOfType 1 13)) [sends .gpp (authenticationResponse (eap (eapOfType 2 13)))]
    ++ on failure [performs eapHandling, deletes partialContext, deletes newKausf, deletes newKseaf, completes primaryAuthentication] [considersNewValid kausf] ++ ends)
  ++ story 4000 "WAGF1" (know [isUe, actsForN5gc] ++ on (asked (eapOfType 1 13)) [sends .gpp (authenticationResponse (eap (eapOfType 2 13)))] ++ on failure [passesToDevice anEapMessage, completes primaryAuthentication] ++ ends)
  ++ story 5000 "RG1" (know [isUe, actsForAun3] ++ on (asked (eapOfType 1 13)) [sends .gpp (authenticationResponse (eap (eapOfType 2 13)))]
    ++ on (success (tlv 0x55 (List.replicate 64 1))) [passesToDevice anEapMessage, performs aun3KeyHandling, generates pairwiseKey, completes primaryAuthentication] ++ ends)
  ++ story 6000 "UE6" (know [isUe] ++ on challenge [sends .gpp (authenticationResponse resStarExample), stores randAndRes, starts t3516]
    ++ on (receives .gpp (securityCommand 0x11 1)) [deletes randAndRes, stops t3516] ++ ends)
  ++ story 7000 "UE7" (know [isUe] ++ refuse ++ on (expires t3520) [performs rrcRelease, barsCell, starts t3510] ++ ends)
  ++ story 8000 "UE8" (know [isUe, establishingEmergency, establishingSession] ++ refuse
    ++ on (expires t3520) [uses currentContext, considersEmergency, starts t3510] [performs rrcRelease, barsCell, requestsReleaseOfOthers] ++ know [releaseHeldBack]
    ++ on establishmentCompleted [requestsReleaseOfOthers] ++ ends)
  ++ story 9000 "UE9" (know [isUe, establishingEmergency] ++ refuse
    ++ on (receives .gpp (securityCommand 0x00 0)) [deemsPassed, stops t3520, performs securityExecution, considersEmergency, starts t3510] ++ ends)
  ++ story 10000 "UE10" (know [isUe] ++ refuse ++ on deemsNetworkFalse [performs rrcRelease, barsCell, starts t3510] ++ ends)
  ++ story 11000 "UE11" (know [isUe] ++ refuse ++ on becomesIdle [stops t3520] ++ ends)
  ++ story 12000 "UE12" (know [isUe] ++ lack [inTaiList] ++ on challenge [] ++ on taiChangesBeforeAnswer [performs answerDiscarded, sends .gpp (registrationRequest 2 gutiExample)] ++ ends)
  ++ story 13000 "AMF13" (know [isNetwork, releaseHeldBack] ++ on establishmentCompleted [tellsSmfReleaseOfOthers] ++ ends)
def authenticationOutcomeSubject : Subject where
  title := "NAS: primary authentication, its outcome in the UE"
  members := [⟨handlesOutcome.watch⟩, ⟨derivesKeysAtSuccess.watch⟩, ⟨derivesKeysAtSuccessOnlySo.watch⟩, ⟨doesNotVerifyEarly.watch⟩, ⟨forgetsChallenge.watch⟩,
    ⟨failsNetwork.watch⟩, ⟨judgesAtExpiry.watch⟩, ⟨sparesNetworkAtExpiry.watch⟩, ⟨releasesAfterEstablishment.watch⟩, ⟨passesAtCommand.watch⟩,
    ⟨mayDropAnswer.watch⟩]
  scenario := authenticationOutcomeScenario
  together := Or.inr (by decide +kernel)

/-! ## The AUTHENTICATION REJECT -/

/-- AUTHENTICATION REJECT messages: integrity protected in a PLMN, in an SNPN and for onboarding services; without protection over each access, below and at the maximum of the counters; for a gateway; discarded. The items stay invalid until they may be valid again. -/
def authenticationRejectScenario : List Event :=
  let refusal : Octets := tlvE 0x78 (eapMessage 4)
  let ended : List Act := [aborts anyProcedure, enters deregistered, deletes suciItem]
  let forgotten : List Act := [setsUpdateStatus roamingNotAllowed, deletes guti5g, deletes taiList, deletes lastTai, deletes ngKsi]
  let asked (x : Access) (o : Octets) : List (Saying × Act) := on (receives x (authenticationRequest 1 (tlvE 0x78 o))) [sends x (authenticationResponse (tlvE 0x78 (eapOfType 2 13)))]
  let aka := eapAka 1 1 (atKdf 1); let tls := eapOfType 1 13
  let atEase := lack [registeredForOnboarding, registeringForOnboarding, usesT3245]
  let challenge := on (receives .gpp (authenticationRequest 1 (challengeExample 1))) [sends .gpp (authenticationResponse resStarExample), starts t3516]
  story 1000 "UE1" (know [isUe, singleRegistration, maintainsCounters, integrityProtected] ++ atEase ++ lack [snpnMode] ++ [(.deed, sends .gpp (registrationRequest 1 suciExample)), (.deed, starts t3510)] ++ challenge
    ++ on (receives .gpp authenticationReject) (ended ++ forgotten ++ [deletes equivalentPlmns, deletes equivalentSnpns, resets registrationCounter, stops t3510, stops t3516, asAuthenticationReject emmParameters, asAuthenticationReject guti4g, asAuthenticationReject epsLastTai, asAuthenticationReject epsTaiList, asAuthenticationReject eKsi,
      invalidates usimWhole, invalidates usimForNonEps, setsToMaximum usimCounter, setsToMaximum usimCounterNon3gpp, setsToMaximum nonGprsCounter]) [startsRandom t3247, stores snpnPermanentlyOnboarding, setsToMaximum entryCounter]
    ++ on uiccRemoved [revalidates usimWhole] ++ ends)
  ++ story 2000 "UE2" (know [isUe, integrityProtected, snpnMode, supportsCredentialsHolder] ++ atEase ++ asked .gpp aka
    ++ on (receives .gpp (authenticationReject refusal)) (ended ++ forgotten ++ [invalidates subscriberEntry, invalidates usimForEntry, setsToMaximum entryCounter, setsToMaximum entryCounterNon3gpp]) [invalidates usimWhole] ++ ends)
  ++ story 3000 "UE3" (know [isUe, integrityProtected, snpnMode, registeredForOnboarding] ++ asked .gpp tls
    ++ on (receives .gpp (authenticationReject refusal)) (ended ++ forgotten ++ [stores snpnPermanentlyOnboarding, enters plmnSearch, performs snpnSelectionAny, setsToMaximum snpnCounterAny]) [invalidates subscriberEntry] ++ ends)
  ++ story 4000 "UE4" (know [isUe, belowMaximum.over .gpp] ++ atEase ++ lack [integrityProtected, snpnMode] ++ asked .gpp tls
    ++ on (receives .gpp (authenticationReject refusal)) (ended ++ [startsRandom t3247, proceedsAs itemPlmn3gpp]) [invalidates usimWhole, invalidates (lasting usimFor5gsOver3gpp)] ++ ends)
  ++ story 5000 "UE5" (know [isUe, singleRegistration, maintainsCounters] ++ atEase ++ lack [integrityProtected, snpnMode, belowMaximum.over .gpp] ++ asked .gpp tls
    ++ on (receives .gpp (authenticationReject refusal)) (ended ++ forgotten.map (·.over .gpp) ++ [startsRandom t3247, asAuthenticationReject guti4g, asAuthenticationReject epsTaiList, asAuthenticationReject eKsi, setsToMaximum usimCounter, setsToMaximum nonGprsCounter, invalidates (lasting usimFor5gsOver3gpp), invalidates (lasting usimForNonEps)])
      ((deletes guti5g).over .non :: [setsToMaximum usimCounterNon3gpp]) ++ ends)
  ++ story 6000 "UE6" (know [isUe, snpnMode] ++ atEase ++ lack [integrityProtected, belowMaximum.over .non] ++ asked .non aka
    ++ on (receives .non (authenticationReject refusal)) (ended ++ forgotten.map (·.over .non) ++ [startsRandom t3247, setsToMaximum entryCounterNon3gpp, invalidates (lasting subscriberEntryForNon3gpp), invalidates (lasting usimForSnpnOverNon3gpp)]) ++ ends)
  ++ story 7000 "WAGF1" (know [isUe, actsForN5gc] ++ lack [belowMaximum.over .non] ++ asked .non tls
    ++ on (receives .non (authenticationReject refusal)) (ended ++ forgotten ++ [startsRandom t3247, invalidates (lasting usimFor5gsOverNon3gpp)]) ++ ends)
  ++ story 8000 "UE8" (know [isUe] ++ atEase ++ lack [integrityProtected]
    ++ on (receives .gpp authenticationReject) [ignores theMessage, performs rrcRelease, barsCell] (ended ++ [startsRandom t3247]) ++ ends)
def authenticationRejectSubject : Subject where
  title := "NAS: primary authentication, the AUTHENTICATION REJECT in the UE"
  members := [⟨endsAfterReject.watch⟩, ⟨discardsReject.watch⟩, ⟨doesNotActOnDiscarded.watch⟩, ⟨mayBarAtDiscard.watch⟩, ⟨forgetsAtReject.watch⟩,
    ⟨invalidatesAtReject.watch⟩, ⟨countsAtReject.watch⟩, ⟨leavesOnboardingSnpn.watch⟩, ⟨excludesAtReject.watch⟩, ⟨delaysAfterReject.watch⟩,
    ⟨forgetsForAccess.watch⟩, ⟨invalidatesForAccess.watch⟩, ⟨keepsOtherAccess.watch⟩, ⟨staysInvalidAfterReject.watch⟩]
  scenario := authenticationRejectScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
