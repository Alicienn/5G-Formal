import FiveG.Nas.AuthenticationUe

/-! How the primary authentication ends in the UE: the EAP-success and EAP-failure messages, the AUTHENTICATION REJECT, T3516 and T3520, a change of the TAI, emergency services (24.501 5.4.1.2.1 to 5.4.1.2.5, 5.4.1.3.3, 5.4.1.3.5, 5.4.1.3.7). What the UE does after a transmission failure of its answer is in `CommonProcedures.lean`. -/
namespace FiveG.Nas

/-! ## EAP-success and EAP-failure -/

/-- The EAP message, the method, and what follows. -/
def handlesOutcomeCases : List StepCase :=
  [([eapIs eapSuccess, byMethod eapAkaPrime], [], [deletes kausf, deletes kseaf, considersNewValid kausf, considersNewValid kseaf, resets sorCounter, resets upuCounter, stores kausf, stores kseaf, stores sorCounter, stores upuCounter]),
   ([eapIs eapSuccess, byMethod eapTls], [], [deletes kausf, deletes kseaf, considersNewValid kausf, considersNewValid kseaf, resets sorCounter, resets upuCounter, stores kausf, stores kseaf, stores sorCounter, stores upuCounter]),
   ([eapIs eapSuccess, byMethod otherMethod], [], [deletes kausf, deletes kseaf, considersNewValid kausf, considersNewValid kseaf, resets sorCounter, resets upuCounter, stores kausf, stores kseaf, stores sorCounter, stores upuCounter]),
   ([eapIs eapFailure, byMethod eapAkaPrime, hasNewKeys], [], [deletes partialContext, deletes newKausf, deletes newKseaf]),
   ([eapIs eapFailure, byMethod eapTls, hasNewKeys], [], [deletes partialContext, deletes newKausf, deletes newKseaf]),
   ([eapIs eapFailure, byMethod otherMethod, hasNewKeys], [], [deletes partialContext, deletes newKausf, deletes newKseaf]),
   ([eapIs eapSuccess], [actsForN5gc, actsForAun3], [performs eapHandling]),
   ([eapIs eapFailure], [actsForN5gc, actsForAun3], [performs eapHandling]),
   ([eapIs eapSuccess], [], [completes primaryAuthentication]),
   ([eapIs eapFailure], [], [completes primaryAuthentication]),
   ([eapIs eapSuccess, actsForN5gc], [], [passesToDevice anEapMessage]),
   ([eapIs eapSuccess, actsForAun3], [], [passesToDevice anEapMessage]),
   ([eapIs eapFailure, actsForN5gc], [], [passesToDevice anEapMessage]),
   ([eapIs eapFailure, actsForAun3], [], [passesToDevice anEapMessage]),
   ([eapIs eapSuccess, actsForAun3, commandGives aun3KeyIe], [], [performs aun3KeyHandling, generates pairwiseKey])]

/-- Upon an EAP-success message, the ME deletes the valid KAUSF and KSEAF, considers the new ones as valid, resets the SOR counter and the UE parameter update counter, and stores the four of them. Upon an EAP-failure message, the UE deletes the partial native 5G NAS security context, the new KAUSF and the new KSEAF, if any were created. In both cases it considers the procedure complete. A gateway acting on behalf of an N5GC or AUN3 device considers it complete too and provides the EAP message to the device; the 5G-RG handles the AUN3 device security key IE and derives the Pairwise master key. -/
abbrev handlesOutcome : Rule (Step getsEapOutcome) where
  sources := [⟨"24.501", "5.4.1.2.2.8"⟩, ⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩, ⟨"24.501", "5.4.1.2.5.2"⟩]
  strength := .must
  actors := ["UE", "ME", "W-AGF", "5G-RG"]
  applies x := x.inCase handlesOutcomeCases
  demands x := x.done = true
  respected := { facts := [(eapIs eapSuccess, true), (byMethod eapAkaPrime, true)], deed := deletes kausf, done := true }
  broken := { facts := [(eapIs eapSuccess, true), (byMethod eapAkaPrime, true)], deed := deletes kausf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesOutcome.watch : Watch handlesOutcome where read := commonAbout (handlesOutcomeCases.flatMap (·.2.2)) isUe getsEapOutcome

/-- The credentials, and the keys. -/
def derivesKeysAtSuccessCases : List StepCase :=
  byMsk.flatMap (fun (so, no) =>
  [(so ++ [eapIs eapSuccess], no ++ [hasNewKeys], [generatesFrom newKausf msk])]) ++
  byEmsk.flatMap (fun (so, no) =>
  [(so ++ [eapIs eapSuccess], no ++ [hasNewKeys], [generatesFrom newKausf emsk])]) ++
  [([eapIs eapSuccess, byMethod eapAkaPrime], [hasNewKeys], [generatesFrom newKseaf newKausf, generatesFrom newKamf newKseaf, creates newPartialContext, stores kamfInContext]),
   ([eapIs eapSuccess, byMethod eapTls], [hasNewKeys], [generatesFrom newKseaf newKausf, generatesFrom newKamf newKseaf, creates newPartialContext, stores kamfInContext]),
   ([eapIs eapSuccess, byMethod otherMethod], [hasNewKeys], [generatesFrom newKseaf newKausf, generatesFrom newKamf newKseaf, creates newPartialContext, stores kamfInContext])]

/-- If the ME has not generated a new KAUSF and KSEAF and has not created a partial native 5G NAS security context before the EAP-success message, it generates a new KAUSF, from the MSK if the credentials used contain an indication to use MSK, otherwise from the EMSK; a new KSEAF from it; the KAMF from the ABBA received with the EAP-success message and the new KSEAF. It creates the partial context identified by the ngKSI and stores the KAMF in it. -/
abbrev derivesKeysAtSuccess : Rule (Step getsEapOutcome) where
  sources := [⟨"24.501", "5.4.1.2.2.8"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase derivesKeysAtSuccessCases
  demands x := x.done = true
  respected := { facts := [(byMethod eapAkaPrime, true), (snpnMode, true), (mskIn usimCredentials, true), (eapIs eapSuccess, true), (byMethod eapTls, false), (byMethod otherMethod, false), (hasNewKeys, false)], deed := generatesFrom newKausf msk, done := true }
  broken := { facts := [(byMethod eapAkaPrime, true), (snpnMode, true), (mskIn usimCredentials, true), (eapIs eapSuccess, true), (byMethod eapTls, false), (byMethod otherMethod, false), (hasNewKeys, false)], deed := generatesFrom newKausf msk, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesKeysAtSuccess.watch : Watch derivesKeysAtSuccess where read := commonAbout (derivesKeysAtSuccessCases.flatMap (·.2.2)) isUe getsEapOutcome

/-- What is not generated or taken. -/
def derivesKeysAtSuccessOnlySoCases : List StepCase :=
  byMsk.flatMap (fun (so, no) =>
  [(so ++ [eapIs eapSuccess], no, [generatesFrom newKausf emsk])]) ++
  byEmsk.flatMap (fun (so, no) =>
  [(so ++ [eapIs eapSuccess], no, [generatesFrom newKausf msk])]) ++
  [([eapIs eapSuccess, hasNewKeys], [], [creates newPartialContext, generatesFrom newKseaf newKausf, generatesFrom newKamf newKseaf]),
   ([eapIs eapFailure], [eapIs eapSuccess], [considersNewValid kausf, considersNewValid kseaf])]

/-- The ME generates the KAUSF from no other key, and generates nothing again if it did it before the EAP-success message; upon an EAP-failure message, it takes no new KAUSF as valid. -/
abbrev derivesKeysAtSuccessOnlySo : Rule (Step getsEapOutcome) where
  sources := [⟨"24.501", "5.4.1.2.2.8"⟩, ⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase derivesKeysAtSuccessOnlySoCases
  demands x := x.done = false
  respected := { facts := [(byMethod eapAkaPrime, true), (snpnMode, true), (mskIn usimCredentials, true), (eapIs eapSuccess, true), (byMethod eapTls, false), (byMethod otherMethod, false)], deed := generatesFrom newKausf emsk, done := false }
  broken := { facts := [(byMethod eapAkaPrime, true), (snpnMode, true), (mskIn usimCredentials, true), (eapIs eapSuccess, true), (byMethod eapTls, false), (byMethod otherMethod, false)], deed := generatesFrom newKausf emsk, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesKeysAtSuccessOnlySo.watch : Watch derivesKeysAtSuccessOnlySo where read := commonAbout (derivesKeysAtSuccessOnlySoCases.flatMap (·.2.2)) isUe getsEapOutcome

/-- The new KAUSF is there, and no EAP-success message has come: with it, the new KAUSF becomes the valid one. -/
def doesNotVerifyEarlyCases : List StepCase :=
  [([hasNewKeys], [], [performs verificationTooEarly])]

/-- The ME does not use the new KAUSF in the verification of a SOR transparent container or UE parameters update transparent container until it receives an EAP-success message. -/
abbrev doesNotVerifyEarly : Rule (Step verifiesContainer) where
  sources := [⟨"24.501", "5.4.1.2.2.3"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase doesNotVerifyEarlyCases
  demands x := x.done = false
  respected := { facts := [(hasNewKeys, true)], deed := performs verificationTooEarly, done := false }
  broken := { facts := [(hasNewKeys, true)], deed := performs verificationTooEarly, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotVerifyEarly.watch : Watch doesNotVerifyEarly where read := commonAbout (doesNotVerifyEarlyCases.flatMap (·.2.2)) isUe verifiesContainer

/-! ## What ends the challenge, T3520 and the TAI -/

/-- What is there, and what becomes of it. The events are in `endsChallenge`. -/
def forgetsChallengeCases : List StepCase :=
  [([holdsRand], [], [deletes randAndRes]),
   ([runs t3516], [], [stops t3516]),
   ([goesIdle, runs t3520], [], [stops t3520])]

/-- The ME deletes the stored RAND and RES* and stops T3516, if running, upon receipt of a SECURITY MODE COMMAND, SERVICE REJECT, REGISTRATION REJECT, REGISTRATION ACCEPT, AUTHENTICATION REJECT or SERVICE ACCEPT message, upon expiry of T3516, and when the UE enters 5GMM-DEREGISTERED, 5GMM-NULL or 5GMM-IDLE mode. When it enters 5GMM-IDLE mode, it stops T3520, if running. -/
abbrev forgetsChallenge : Rule (Step endsChallenge) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.3"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase forgetsChallengeCases
  demands x := x.done = true
  respected := { facts := [(holdsRand, true)], deed := deletes randAndRes, done := true }
  broken := { facts := [(holdsRand, true)], deed := deletes randAndRes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsChallenge.watch : Watch forgetsChallenge where read := commonAbout (forgetsChallengeCases.flatMap (·.2.2)) isUe endsChallenge

/-- What follows. -/
def failsNetworkCases : List StepCase :=
  [([], [], [performs rrcRelease, barsCell]),
   ([stoppedBefore t3510], [], [starts t3510]),
   ([stoppedBefore t3517], [], [starts t3517]),
   ([stoppedBefore t3521], [], [starts t3521])]

/-- If the UE deems that the network has failed the authentication check, it requests RRC to locally release the RRC connection, treats the active cell as barred, and starts again the timers that it had stopped at the first failed challenge. -/
abbrev failsNetwork : Rule (Step deemsNetworkFalse) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase failsNetworkCases
  demands x := x.done = true
  respected := { facts := [], deed := performs rrcRelease, done := true }
  broken := { facts := [], deed := performs rrcRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failsNetwork.watch : Watch failsNetwork where read := commonAbout (failsNetworkCases.flatMap (·.2.2)) isUe deemsNetworkFalse

/-- The emergency service, and what follows. -/
def judgesAtExpiryCases : List StepCase :=
  [([], [inEmergency, hasEmergency, establishingEmergency], [performs rrcRelease, barsCell]),
   ([stoppedBefore t3510], [inEmergency], [starts t3510]),
   ([stoppedBefore t3517], [inEmergency], [starts t3517]),
   ([stoppedBefore t3521], [inEmergency], [starts t3521]),
   ([hasEmergency], [], [uses currentContext, considersEmergency]),
   ([establishingEmergency], [], [uses currentContext, considersEmergency]),
   ([hasEmergency], [establishingSession], [requestsReleaseOfOthers]),
   ([establishingEmergency], [establishingSession], [requestsReleaseOfOthers]),
   ([hasEmergency, stoppedBefore t3510], [], [starts t3510]),
   ([hasEmergency, stoppedBefore t3517], [], [starts t3517]),
   ([hasEmergency, stoppedBefore t3521], [], [starts t3521]),
   ([establishingEmergency, stoppedBefore t3510], [], [starts t3510]),
   ([establishingEmergency, stoppedBefore t3517], [], [starts t3517]),
   ([establishingEmergency, stoppedBefore t3521], [], [starts t3521])]

/-- When T3520 expires and no emergency service is started or ongoing, the UE deems that the network has failed the authentication check and proceeds as in this case. If it has or establishes an emergency PDU session, it continues using the current security context, if any, and releases all non-emergency PDU sessions, if any, by the UE-requested procedure, unless a PDU session establishment is ongoing; it starts again the timers that it had stopped and whose procedures are not completed, and considers itself registered for emergency services. -/
abbrev judgesAtExpiry : Rule (Step (expires t3520)) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase judgesAtExpiryCases
  demands x := x.done = true
  respected := { facts := [(inEmergency, false), (hasEmergency, false), (establishingEmergency, false)], deed := performs rrcRelease, done := true }
  broken := { facts := [(inEmergency, false), (hasEmergency, false), (establishingEmergency, false)], deed := performs rrcRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def judgesAtExpiry.watch : Watch judgesAtExpiry where read := commonAbout (judgesAtExpiryCases.flatMap (·.2.2)) isUe (expires t3520)

/-- The emergency PDU session, and what is not done. -/
def sparesNetworkAtExpiryCases : List StepCase :=
  [([hasEmergency], [], [performs rrcRelease, barsCell, deemsNetworkFalse]),
   ([establishingEmergency], [], [performs rrcRelease, barsCell, deemsNetworkFalse]),
   ([hasEmergency, establishingSession], [], [requestsReleaseOfOthers]),
   ([establishingEmergency, establishingSession], [], [requestsReleaseOfOthers])]

/-- When T3520 expires and the UE has or establishes an emergency PDU session, it does not deem that the network has failed the authentication check, and does not behave as in this case. While a PDU session establishment is ongoing, it does not yet release the other PDU sessions. -/
abbrev sparesNetworkAtExpiry : Rule (Step (expires t3520)) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sparesNetworkAtExpiryCases
  demands x := x.done = false
  respected := { facts := [(hasEmergency, true)], deed := performs rrcRelease, done := false }
  broken := { facts := [(hasEmergency, true)], deed := performs rrcRelease, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sparesNetworkAtExpiry.watch : Watch sparesNetworkAtExpiry where read := commonAbout (sparesNetworkAtExpiryCases.flatMap (·.2.2)) isUe (expires t3520)

/-- The node, and the release that it held back. -/
def releasesAfterEstablishmentCases : List StepCase :=
  [([isUe, releaseHeldBack], [], [requestsReleaseOfOthers]),
   ([isNetwork, releaseHeldBack], [], [tellsSmfReleaseOfOthers])]

/-- Once the PDU session establishment that was ongoing is completed, the UE that has to release the non-emergency PDU sessions after an expiry of T3520 does it by the UE-requested procedure, and the AMF that spared the UE in an authentication failure indicates to the SMF to do it. -/
abbrev releasesAfterEstablishment : Rule (Step establishmentCompleted) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE", "AMF", "network"]
  applies x := x.inCase releasesAfterEstablishmentCases
  demands x := x.done = true
  respected := { facts := [(isUe, true), (releaseHeldBack, true)], deed := requestsReleaseOfOthers, done := true }
  broken := { facts := [(isUe, true), (releaseHeldBack, true)], deed := requestsReleaseOfOthers, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterEstablishment.watch : Watch releasesAfterEstablishment where read := commonOnBoth (releasesAfterEstablishmentCases.flatMap (·.2.2)) establishmentCompleted

/-- The emergency PDU session, and what follows. -/
def passesAtCommandCases : List StepCase :=
  [([hasEmergency, runs t3520], [], [deemsPassed, stops t3520, performs securityExecution, considersEmergency]),
   ([establishingEmergency, runs t3520], [], [deemsPassed, stops t3520, performs securityExecution, considersEmergency]),
   ([hasEmergency, runs t3520, stoppedBefore t3510], [], [starts t3510]),
   ([hasEmergency, runs t3520, stoppedBefore t3517], [], [starts t3517]),
   ([hasEmergency, runs t3520, stoppedBefore t3521], [], [starts t3521]),
   ([establishingEmergency, runs t3520, stoppedBefore t3510], [], [starts t3510]),
   ([establishingEmergency, runs t3520, stoppedBefore t3517], [], [starts t3517]),
   ([establishingEmergency, runs t3520, stoppedBefore t3521], [], [starts t3521])]

/-- If a UE that has or establishes an emergency PDU session receives a SECURITY MODE COMMAND while T3520 runs, it deems that the network has passed the authentication check successfully, stops T3520 and executes the security mode control procedure. It starts again the timers that it had stopped and whose procedures are not completed, and considers itself registered for emergency services. -/
abbrev passesAtCommand : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesAtCommandCases
  demands x := x.done = true
  respected := { facts := [(hasEmergency, true), (runs t3520, true)], deed := deemsPassed, done := true }
  broken := { facts := [(hasEmergency, true), (runs t3520, true)], deed := deemsPassed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesAtCommand.watch : Watch passesAtCommand where read := commonAbout (passesAtCommandCases.flatMap (·.2.2)) isUe (gets securityCommandName)

/-- The TAI, and the option. -/
def mayDropAnswerCases : List StepCase :=
  [([], [inTaiList], [performs answerDiscarded, updating (comesToSend registrationRequestName)])]

/-- If the current TAI is not in the TAI list before the AUTHENTICATION RESPONSE is sent, the UE may discard sending it and continue with the initiation of the registration procedure for mobility and periodic registration update. -/
abbrev mayDropAnswer : Rule (Step taiChangesBeforeAnswer) where
  sources := [⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDropAnswerCases
  demands x := x.done = true
  respected := { facts := [(inTaiList, false)], deed := performs answerDiscarded, done := true }
  broken := { facts := [(inTaiList, false)], deed := performs answerDiscarded, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDropAnswer.watch : Watch mayDropAnswer where read := commonAbout (mayDropAnswerCases.flatMap (·.2.2)) isUe taiChangesBeforeAnswer

end FiveG.Nas
