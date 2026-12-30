import FiveG.Nas.CommonReading

/-! The security mode control in the UE (24.501 5.4.2.1, 5.4.2.2, 5.4.2.3, 5.4.2.5, 5.4.2.6), what its SECURITY MODE COMPLETE contains (24.501 8.2.26), and what both sides do once the procedure is completed. -/
namespace FiveG.Nas

/-! ## Whether the command can be accepted -/

/-- Upon receipt of the SECURITY MODE COMMAND, the UE performs the integrity check and checks that the Replayed UE security capabilities have not been altered. -/
abbrev checksCommand : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [performs integrityCheck, performs capabilityCheck]
  demands x := x.done = true
  respected := { facts := [], deed := performs integrityCheck, done := true }
  broken := { facts := [], deed := performs integrityCheck, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksCommand.watch : Watch checksCommand where read := commonAbout [performs integrityCheck, performs capabilityCheck] isUe (gets securityCommandName)

/-- For whom the UE side can accept 5G-IA0. -/
def acceptsNull : List Act := [registeredForEmergency, during emergencyRegistration, establishingEmergency, hasEmergency, actsForFnRg, actsForN5gc, actsForAun3]
/-- What is known of the checks is coherent: a command that fails one of them is not one that can be accepted. -/
abbrev Step.coherentChecks {c : Act} {p : Part} (x : Step c p) : Prop := ¬ x.is canAccept ∨ (¬ x.isNot integrityProtected ∧ ¬ x.is capabilitiesAltered ∧ ¬ (x.is (commandGives nullIntegrity) ∧ ∀ a ∈ acceptsNull, x.isNot a))

/-- Whether the command can be accepted, and the answer. -/
def answersCommandCases : List StepCase :=
  [([canAccept], [], [comesToSend securityCompleteName]),
   ([], [canAccept], [comesToSend securityRejectName]),
   ([], [integrityProtected], [comesToSend securityRejectName]),
   ([capabilitiesAltered], [], [comesToSend securityRejectName])]

/-- If the SECURITY MODE COMMAND can be accepted, the UE sends a SECURITY MODE COMPLETE. If it cannot, as when it fails the integrity check or the replayed capabilities were altered, the UE sends a SECURITY MODE REJECT. -/
abbrev answersCommand : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩, ⟨"24.501", "5.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.coherentChecks ∧ x.inCase answersCommandCases
  demands x := x.done = true
  respected := { facts := [(canAccept, true)], deed := comesToSend securityCompleteName, done := true }
  broken := { facts := [(canAccept, true)], deed := comesToSend securityCompleteName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersCommand.watch : Watch answersCommand where read := commonAbout (answersCommandCases.flatMap (·.2.2)) isUe (gets securityCommandName)

/-- 5G-IA0 without any of the reasons to accept it; the other cases; the answer that does not come. -/
def answersCommandOnlySoCases : List StepCase :=
  [([commandGives nullIntegrity], [registeredForEmergency, during emergencyRegistration, establishingEmergency, hasEmergency, actsForFnRg, actsForN5gc, actsForAun3], [comesToSend securityCompleteName]),
   ([], [canAccept], [comesToSend securityCompleteName]),
   ([], [integrityProtected], [comesToSend securityCompleteName]),
   ([capabilitiesAltered], [], [comesToSend securityCompleteName]),
   ([canAccept], [], [comesToSend securityRejectName])]

/-- The UE accepts no SECURITY MODE COMMAND that cannot be accepted, and rejects none that can. It accepts 5G-IA0 only if it is registered for emergency services, performs initial registration for emergency services, establishes or has an emergency PDU session, or if it is the W-AGF acting on behalf of the FN-RG or of the N5GC device, or the 5G-RG acting on behalf of the AUN3 device. -/
abbrev answersCommandOnlySo : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩, ⟨"24.501", "5.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.coherentChecks ∧ x.inCase answersCommandOnlySoCases
  demands x := x.done = false
  respected := { facts := [(commandGives nullIntegrity, true), (registeredForEmergency, false), (during emergencyRegistration, false), (establishingEmergency, false), (hasEmergency, false), (actsForFnRg, false), (actsForN5gc, false), (actsForAun3, false)], deed := comesToSend securityCompleteName, done := false }
  broken := { facts := [(commandGives nullIntegrity, true), (registeredForEmergency, false), (during emergencyRegistration, false), (establishingEmergency, false), (hasEmergency, false), (actsForFnRg, false), (actsForN5gc, false), (actsForAun3, false)], deed := comesToSend securityCompleteName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersCommandOnlySo.watch : Watch answersCommandOnlySo where read := commonAbout (answersCommandOnlySoCases.flatMap (·.2.2)) isUe (gets securityCommandName)

/-- When the UE processes the command; when it accepts it. -/
def processesNullCommandCases : List StepCase :=
  [([commandGives nullProtection, during emergencyRegistration], [], [processesCommand]),
   ([commandGives nullProtection, during anUpdate, hasEmergency], [], [processesCommand]),
   ([commandGives nullProtection, during aService, hasEmergency], [], [processesCommand]),
   ([commandGives nullProtection, justAuthenticated, hasEmergency], [], [processesCommand]),
   ([commandGives nullProtection, justAuthenticated, establishingEmergency], [], [processesCommand]),
   ([commandGives nullProtection, canAccept, during emergencyRegistration], [], [performs localKamf]),
   ([commandGives nullProtection, canAccept, during anUpdate, hasEmergency], [], [performs localKamf]),
   ([commandGives nullProtection, canAccept, during aService, hasEmergency], [], [performs localKamf]),
   ([commandGives nullProtection, canAccept, justAuthenticated, hasEmergency], [], [performs localKamf]),
   ([commandGives nullProtection, canAccept, justAuthenticated, establishingEmergency], [], [performs localKamf])]

/-- The UE processes a SECURITY MODE COMMAND with ngKSI "000", 5G-IA0 and 5G-EA0 during an initial registration for emergency services, during a registration update or a service request with an emergency PDU session, and after a primary authentication when it has or establishes one. If it accepts it, it creates a locally generated KAMF. -/
abbrev processesNullCommand : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase processesNullCommandCases
  demands x := x.done = true
  respected := { facts := [(commandGives nullProtection, true), (during emergencyRegistration, true)], deed := processesCommand, done := true }
  broken := { facts := [(commandGives nullProtection, true), (during emergencyRegistration, true)], deed := processesCommand, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def processesNullCommand.watch : Watch processesNullCommand where read := commonAbout (processesNullCommandCases.flatMap (·.2.2)) isUe (gets securityCommandName)

/-- For whom the UE derives the context locally. -/
def derivesLocalContextCases : List StepCase :=
  [([commandGives nullProtection, registeredForEmergency], [], [takesIntoUse localContext, deletes existingContext]),
   ([commandGives nullProtection, during emergencyRegistration], [], [takesIntoUse localContext, deletes existingContext]),
   ([commandGives nullProtection, establishingEmergency], [], [takesIntoUse localContext, deletes existingContext]),
   ([commandGives nullProtection, hasEmergency], [], [takesIntoUse localContext, deletes existingContext]),
   ([commandGives nullProtection, actsForFnRg], [], [takesIntoUse localContext, deletes existingContext]),
   ([commandGives nullProtection, actsForN5gc], [], [takesIntoUse localContext, deletes existingContext]),
   ([commandGives nullProtection, actsForAun3], [], [takesIntoUse localContext, deletes existingContext])]

/-- With ngKSI "000", 5G-IA0 and 5G-EA0, a UE with emergency services or a gateway that acts on behalf of another device locally derives a context and takes it into use, and deletes its existing current context. -/
abbrev derivesLocalContext : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase derivesLocalContextCases
  demands x := x.done = true
  respected := { facts := [(commandGives nullProtection, true), (registeredForEmergency, true)], deed := takesIntoUse localContext, done := true }
  broken := { facts := [(commandGives nullProtection, true), (registeredForEmergency, true)], deed := takesIntoUse localContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesLocalContext.watch : Watch derivesLocalContext where read := commonAbout (derivesLocalContextCases.flatMap (·.2.2)) isUe (gets securityCommandName)

/-! ## What the UE does with the command -/

/-- When the SECURITY MODE COMMAND includes an EAP-success message, the UE handles it and the ABBA as the clauses on the EAP based primary authentication say. -/
abbrev handlesEapSuccess : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (commandGives eapSuccessIe) ∧ x.concerns [performs eapSuccessHandling]
  demands x := x.done = true
  respected := { facts := [(commandGives eapSuccessIe, true)], deed := performs eapSuccessHandling, done := true }
  broken := { facts := [(commandGives eapSuccessIe, true)], deed := performs eapSuccessHandling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesEapSuccess.watch : Watch handlesEapSuccess where read := commonAbout [performs eapSuccessHandling] isUe (gets securityCommandName)

/-- The context that the UE takes into use, and the one that it deletes. -/
def takesContextCases : List StepCase :=
  [([canAccept], [], [takesIntoUse indicatedContext]),
   ([commandGives nativeFlag, matchesNonCurrent, currentIsMapped], [], [takesIntoUse nonCurrentNative, deletes mappedContext])]

/-- If the SECURITY MODE COMMAND can be accepted, the UE takes the context that it indicates into use. If the flag is "native security context" and the ngKSI matches a valid non-current native context while the current one is mapped, the UE takes this non-current one into use and deletes the mapped one. -/
abbrev takesContext : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesContextCases
  demands x := x.done = true
  respected := { facts := [(canAccept, true)], deed := takesIntoUse indicatedContext, done := true }
  broken := { facts := [(canAccept, true)], deed := takesIntoUse indicatedContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesContext.watch : Watch takesContext where read := commonAbout (takesContextCases.flatMap (·.2.2)) isUe (gets securityCommandName)

/-- The UE ignores the Replayed S1 UE security capabilities IE if this IE is included. -/
abbrev ignoresReplayedS1 : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (commandGives replayedS1) ∧ x.concerns [ignores replayedS1]
  demands x := x.done = true
  respected := { facts := [(commandGives replayedS1, true)], deed := ignores replayedS1, done := true }
  broken := { facts := [(commandGives replayedS1, true)], deed := ignores replayedS1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresReplayedS1.watch : Watch ignoresReplayedS1 where read := commonAbout [ignores replayedS1] isUe (gets securityCommandName)

/-- When the uplink NAS COUNT is reset. -/
def resetsUplinkCountCases : List StepCase :=
  [([canAccept, newFrom5gAka], [], [resets uplinkCount]),
   ([canAccept, newFromEap], [], [resets uplinkCount]),
   ([canAccept, commandGives mappedFlag], [matchesMapped], [resets uplinkCount])]

/-- If the SECURITY MODE COMMAND can be accepted, the UE resets the uplink NAS COUNT if it takes into use a context created by a successful primary authentication, or if the flag is "mapped security context" and the ngKSI is not that of a current mapped context. -/
abbrev resetsUplinkCount : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetsUplinkCountCases
  demands x := x.done = true
  respected := { facts := [(canAccept, true), (newFrom5gAka, true)], deed := resets uplinkCount, done := true }
  broken := { facts := [(canAccept, true), (newFrom5gAka, true)], deed := resets uplinkCount, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsUplinkCount.watch : Watch resetsUplinkCount where read := commonAbout (resetsUplinkCountCases.flatMap (·.2.2)) isUe (gets securityCommandName)

/-- Whether the check succeeded with an estimated count of 0, and the value. -/
def setsDownlinkCases : List StepCase :=
  [([canAccept, bringsNew, countZero], [commandGives nullIntegrity], [setsDownlinkCount toZero]),
   ([canAccept, bringsNew], [countZero, commandGives nullIntegrity], [setsDownlinkCount toUsed])]

/-- If the SECURITY MODE COMMAND can be accepted, takes a new context into use and does not select 5G-IA0, the UE sets the downlink NAS COUNT of this context to 0 if the integrity check succeeded with an estimated downlink NAS COUNT of 0, otherwise to the one used for the successful check. -/
abbrev setsDownlink : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase setsDownlinkCases
  demands x := x.done = true
  respected := { facts := [(canAccept, true), (bringsNew, true), (countZero, true), (commandGives nullIntegrity, false)], deed := setsDownlinkCount toZero, done := true }
  broken := { facts := [(canAccept, true), (bringsNew, true), (countZero, true), (commandGives nullIntegrity, false)], deed := setsDownlinkCount toZero, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsDownlink.watch : Watch setsDownlink where read := commonAbout (setsDownlinkCases.flatMap (·.2.2)) isUe (gets securityCommandName)

/-- What the command says, and what the UE does. -/
def derivesNewKamfCases : List StepCase :=
  [([commandGives derivationBit], [], [performs horizontalDerivation, zeroesBothCounts]),
   ([commandGives mappedFlag], [], [performs ksiCheck])]

/-- If the horizontal derivation parameter indicates "KAMF derivation is required", the UE derives a new K'AMF and sets both NAS COUNTs to zero. When the flag is "mapped security context", it checks whether the ngKSI is that of its current mapped context. -/
abbrev derivesNewKamf : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase derivesNewKamfCases
  demands x := x.done = true
  respected := { facts := [(commandGives derivationBit, true)], deed := performs horizontalDerivation, done := true }
  broken := { facts := [(commandGives derivationBit, true)], deed := performs horizontalDerivation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesNewKamf.watch : Watch derivesNewKamf where read := commonAbout (derivesNewKamfCases.flatMap (·.2.2)) isUe (gets securityCommandName)

/-- If the ngKSI is that of its current mapped context, the UE does not generate the K'AMF again. -/
abbrev doesNotRegenerate : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (commandGives mappedFlag) ∧ x.is matchesMapped ∧ x.concerns [performs mappedGeneration]
  demands x := x.done = false
  respected := { facts := [(commandGives mappedFlag, true), (matchesMapped, true)], deed := performs mappedGeneration, done := false }
  broken := { facts := [(commandGives mappedFlag, true), (matchesMapped, true)], deed := performs mappedGeneration, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotRegenerate.watch : Watch doesNotRegenerate where read := commonAbout [performs mappedGeneration] isUe (gets securityCommandName)

/-- If the procedure follows a successful 5G AKA and brings the partial native context into use, and the UE accepts the command, the ME deletes the valid KAUSF and KSEAF, considers the new ones as valid, resets the SOR counter and the UE parameter update counter, and stores the four of them. -/
abbrev renewsKausf : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.is newFrom5gAka ∧ x.is canAccept ∧ x.concerns [deletes kausf, deletes kseaf, considersNewValid kausf, considersNewValid kseaf, resets sorCounter, resets upuCounter, stores kausf, stores kseaf, stores sorCounter, stores upuCounter]
  demands x := x.done = true
  respected := { facts := [(newFrom5gAka, true), (canAccept, true)], deed := deletes kausf, done := true }
  broken := { facts := [(newFrom5gAka, true), (canAccept, true)], deed := deletes kausf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def renewsKausf.watch : Watch renewsKausf where read := commonAbout [deletes kausf, deletes kseaf, considersNewValid kausf, considersNewValid kseaf, resets sorCounter, resets upuCounter, stores kausf, stores kseaf, stores sorCounter, stores upuCounter] isUe (gets securityCommandName)

/-- The ME uses the valid KAUSF in the verification of the SOR transparent container and UE parameters update transparent container that it receives. -/
abbrev verifiesWithKausf : Rule (Step verifiesContainer) where
  sources := [⟨"24.501", "5.4.2.1"⟩, ⟨"24.501", "5.4.1.2.2.8"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.concerns [performs verificationWithNew]
  demands x := x.done = true
  respected := { facts := [], deed := performs verificationWithNew, done := true }
  broken := { facts := [], deed := performs verificationWithNew, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verifiesWithKausf.watch : Watch verifiesWithKausf where read := commonAbout [performs verificationWithNew] isUe verifiesContainer

/-- If the UE operating in single-registration mode receives the Selected EPS NAS security algorithms IE, it uses it as 33.501 says. -/
abbrev usesEpsAlgorithms : Rule (Step (gets securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (commandGives epsIe) ∧ x.is singleRegistration ∧ x.concerns [uses epsAlgorithms]
  demands x := x.done = true
  respected := { facts := [(commandGives epsIe, true), (singleRegistration, true)], deed := uses epsAlgorithms, done := true }
  broken := { facts := [(commandGives epsIe, true), (singleRegistration, true)], deed := uses epsAlgorithms, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesEpsAlgorithms.watch : Watch usesEpsAlgorithms where read := commonAbout [uses epsAlgorithms] isUe (gets securityCommandName)

/-- After an inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode in a network with the N26 interface, a UE in single-registration mode sets the Selected EPS NAS security algorithms of its context to those received from the source MME. -/
abbrev keepsEpsOfMme : Rule (Step arrivesFromS1) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is networkSupportsN26 ∧ x.concerns [setsEpsFromMme]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true)], deed := setsEpsFromMme, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true)], deed := setsEpsFromMme, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsEpsOfMme.watch : Watch keepsEpsOfMme where read := commonAbout [setsEpsFromMme] isUe arrivesFromS1

/-! ## The SECURITY MODE COMPLETE -/

/-- The UE integrity protects and ciphers the SECURITY MODE COMPLETE with the selected algorithms and the keys based on the KAMF or mapped K'AMF that the ngKSI indicates, and sets the security header type to "integrity protected and ciphered with new 5G NAS security context". -/
abbrev protectsComplete : Rule (Step (sendsKind securityCompleteName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩, ⟨"24.501", "4.4.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader]
  demands x := x.done = true
  respected := { facts := [], deed := protects withKsiKey, done := true }
  broken := { facts := [], deed := protects withKsiKey, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectsComplete.watch : Watch protectsComplete where read := commonAbout [protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] isUe (sendsKind securityCompleteName)

/-- Who answers, and with which identity. -/
def givesItsIdentityCases : List StepCase :=
  [([commandGives imeisvRequest, supports3gppAccess], [actsForFnRg, actsForN5gc, actsForAun3, withoutImei], [completeGives itsImeisv]),
   ([commandGives imeisvRequest, supportsNon3gppNas], [supports3gppAccess, actsForFnRg, actsForN5gc, actsForAun3, withoutImei], [completeGives itsEui64]),
   ([commandGives imeisvRequest, actsForFnRg], [], [completeGives itsMac]),
   ([commandGives imeisvRequest, actsForN5gc], [], [completeGives itsMac]),
   ([commandGives imeisvRequest, actsForAun3], [], [completeGives itsMac]),
   ([commandGives imeisvRequest, withoutImei], [], [completeGives itsMac])]

/-- If the IMEISV is requested, a UE that supports a 3GPP access technology includes its IMEISV, a UE that supports none but NAS over non-3GPP access its EUI-64. A 5G-RG without IMEISV and IMEI or acting on behalf of the AUN3 device, and the W-AGF acting on behalf of the FN-RG or the N5GC device, include the MAC address and its usage restriction indication. -/
abbrev givesItsIdentity : Rule (Step (sendsKind securityCompleteName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩, ⟨"24.501", "8.2.26.2"⟩, ⟨"24.501", "8.2.26.4"⟩]
  strength := .must
  actors := ["UE", "5G-RG", "W-AGF"]
  applies x := x.inCase givesItsIdentityCases
  demands x := x.done = true
  respected := { facts := [(commandGives imeisvRequest, true), (supports3gppAccess, true), (actsForFnRg, false), (actsForN5gc, false), (actsForAun3, false), (withoutImei, false)], deed := completeGives itsImeisv, done := true }
  broken := { facts := [(commandGives imeisvRequest, true), (supports3gppAccess, true), (actsForFnRg, false), (actsForN5gc, false), (actsForAun3, false), (withoutImei, false)], deed := completeGives itsImeisv, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesItsIdentity.watch : Watch givesItsIdentity where read := commonAbout (givesItsIdentityCases.flatMap (·.2.2)) isUe (sendsKind securityCompleteName)

/-- The ongoing procedure, and why the message is sent again. -/
def returnsRequestCases : List StepCase :=
  [([commandGives retransmissionBit, during aRegistration], [], [completeGives entireRequest]),
   ([commandGives retransmissionBit, during aDeregistration], [], [completeGives entireRequest]),
   ([commandGives retransmissionBit, during aService], [], [completeGives entireRequest]),
   ([during aRegistration], [hadContext], [completeGives entireRequest])]

/-- If, during a registration, de-registration or service request, the SECURITY MODE COMMAND requests the retransmission of the initial NAS message, or if the UE had sent the REGISTRATION REQUEST without a valid context, the UE includes the entire initial NAS message in the NAS message container IE of the SECURITY MODE COMPLETE. -/
abbrev returnsRequest : Rule (Step (sendsKind securityCompleteName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩, ⟨"24.501", "8.2.26.3"⟩, ⟨"24.501", "4.4.6"⟩, ⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase returnsRequestCases
  demands x := x.done = true
  respected := { facts := [(commandGives retransmissionBit, true), (during aRegistration, true)], deed := completeGives entireRequest, done := true }
  broken := { facts := [(commandGives retransmissionBit, true), (during aRegistration, true)], deed := completeGives entireRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnsRequest.watch : Watch returnsRequest where read := commonAbout (returnsRequestCases.flatMap (·.2.2)) isUe (sendsKind securityCompleteName)

/-- The retransmitted CONTROL PLANE SERVICE REQUEST has no non-cleartext IE except the Uplink data status IE. -/
abbrev returnsOnlyCleartext : Rule (Step (sendsKind securityCompleteName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (commandGives retransmissionBit) ∧ x.is (during aControlPlaneService) ∧ x.concerns [completeGives otherIes]
  demands x := x.done = false
  respected := { facts := [(commandGives retransmissionBit, true), (during aControlPlaneService, true)], deed := completeGives otherIes, done := false }
  broken := { facts := [(commandGives retransmissionBit, true), (during aControlPlaneService, true)], deed := completeGives otherIes, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnsOnlyCleartext.watch : Watch returnsOnlyCleartext where read := commonAbout [completeGives otherIes] isUe (sendsKind securityCompleteName)

/-- The retransmitted CONTROL PLANE SERVICE REQUEST may include the Uplink data status IE. -/
abbrev mayReturnUplinkStatus : Rule (Step (sendsKind securityCompleteName)) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is (commandGives retransmissionBit) ∧ x.is (during aControlPlaneService) ∧ x.concerns [completeGives uplinkStatusIe]
  demands x := x.done = true
  respected := { facts := [(commandGives retransmissionBit, true), (during aControlPlaneService, true)], deed := completeGives uplinkStatusIe, done := true }
  broken := { facts := [(commandGives retransmissionBit, true), (during aControlPlaneService, true)], deed := completeGives uplinkStatusIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReturnUplinkStatus.watch : Watch mayReturnUplinkStatus where read := commonAbout [completeGives uplinkStatusIe] isUe (sendsKind securityCompleteName)

/-! ## The SECURITY MODE REJECT -/

/-- If the UE detects that the Replayed UE security capabilities have been altered, the 5GMM cause of the SECURITY MODE REJECT is #23. -/
abbrev givesMismatch : Rule (Step (sendsKind securityRejectName)) where
  sources := [⟨"24.501", "5.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is capabilitiesAltered ∧ x.concerns [givesCause 23]
  demands x := x.done = true
  respected := { facts := [(capabilitiesAltered, true)], deed := givesCause 23, done := true }
  broken := { facts := [(capabilitiesAltered, true)], deed := givesCause 23, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesMismatch.watch : Watch givesMismatch where read := commonAbout [givesCause 23] isUe (sendsKind securityRejectName)

/-- The 5GMM cause of a SECURITY MODE REJECT is typically #23 or #24. -/
abbrev mayGiveRejectCauses : Rule (Step (sendsKind securityRejectName)) where
  sources := [⟨"24.501", "5.4.2.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.concerns [givesCause 23, givesCause 24]
  demands x := x.done = true
  respected := { facts := [], deed := givesCause 23, done := true }
  broken := { facts := [], deed := givesCause 23, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveRejectCauses.watch : Watch mayGiveRejectCauses where read := commonAbout [givesCause 23, givesCause 24] isUe (sendsKind securityRejectName)

/-- For the resources allocated for the registration procedure for mobility and periodic registration update. -/
def updateResourceRelease := "local release of the resources allocated for the registration procedure"

/-- The ongoing procedure for the fallback; the suitable E-UTRA cell found; the change to S1 mode. -/
def fallsBackToEutraCases : List StepCase :=
  [([during aFallbackService], [], [aborts serviceProcedure, stops t3517, performs n1Release, performs resourceRelease, enters registeredState, performs eutraCellSelection]),
   ([during anUpdate, updateForFallback], [], [aborts registrationProcedure, stops t3510, performs n1Release, performs updateResourceRelease, enters registeredState, performs eutraCellSelection]),
   ([during aFallbackService, foundEutra], [], [performs eutraProcedures]),
   ([during anUpdate, updateForFallback, foundEutra], [], [performs eutraProcedures]),
   ([during aFallbackService, nowInS1, singleRegistration], [], [disablesN1 .gpp]),
   ([during anUpdate, updateForFallback, nowInS1, singleRegistration], [], [disablesN1 .gpp])]

/-- If the UE does not accept the command during a service request for emergency services fallback, it aborts this procedure, stops T3517, locally releases the N1 NAS signalling connection and the resources of the procedure, enters 5GMM-REGISTERED, and attempts to select an E-UTRA cell. During a registration update for such a fallback, it does the same with this procedure and T3510. In a suitable E-UTRA cell, it proceeds with the EMM or 5GMM procedures; in single-registration mode, once in S1 mode, it disables the N1 mode capability for 3GPP access. -/
abbrev fallsBackToEutra : Rule (Step (sendsKind securityRejectName)) where
  sources := [⟨"24.501", "5.4.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallsBackToEutraCases
  demands x := x.done = true
  respected := { facts := [(during aFallbackService, true)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(during aFallbackService, true)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallsBackToEutra.watch : Watch fallsBackToEutra where read := commonAbout (fallsBackToEutraCases.flatMap (·.2.2)) isUe (sendsKind securityRejectName)

/-! ## Once the procedure is completed -/

/-- After a completed procedure; from the rejection on. -/
def usesSelectedAlgorithmsCases : List StepCase :=
  [([securityWasCompleted], [], [protects withSelected]),
   ([hadContext], [securityWasCompleted], [protects withFormer])]

/-- After the SECURITY MODE COMPLETE, the UE and the AMF integrity protect and cipher all signalling messages with the selected algorithms. The SECURITY MODE REJECT and the messages after it are protected with the context in use before the procedure, if any. -/
abbrev usesSelectedAlgorithms : Rule (Step sendsAfterSecurity) where
  sources := [⟨"24.501", "5.4.2.3"⟩, ⟨"24.501", "5.4.2.4"⟩, ⟨"24.501", "5.4.2.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase usesSelectedAlgorithmsCases
  demands x := x.done = true
  respected := { facts := [(securityWasCompleted, true)], deed := protects withSelected, done := true }
  broken := { facts := [(securityWasCompleted, true)], deed := protects withSelected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesSelectedAlgorithms.watch : Watch usesSelectedAlgorithms where read := commonOnBoth (usesSelectedAlgorithmsCases.flatMap (·.2.2)) sendsAfterSecurity

/-- The activation; when the NAS COUNTs are set to zero. -/
def activatesOverOtherCases : List StepCase :=
  [([bringsNew, samePlmnOnBoth], [connectedElsewhere], [activatesElsewhere]),
   ([bringsNew, samePlmnOnBoth, commandGives derivationBit], [connectedElsewhere], [zeroesElsewhere]),
   ([bringsNew, samePlmnOnBoth, authenticatedBefore], [connectedElsewhere], [zeroesElsewhere])]

/-- When a new context is taken into use over one access and the UE is registered to the same PLMN over both, the AMF and the UE activate it for the other access if the UE is in 5GMM-IDLE mode there. They set the NAS COUNTs of this access to zero if K'AMF was derived horizontally or a primary authentication was completed before. -/
abbrev activatesOverOther : Rule (Step securityCompletes) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase activatesOverOtherCases
  demands x := x.done = true
  respected := { facts := [(bringsNew, true), (samePlmnOnBoth, true), (connectedElsewhere, false)], deed := activatesElsewhere, done := true }
  broken := { facts := [(bringsNew, true), (samePlmnOnBoth, true), (connectedElsewhere, false)], deed := activatesElsewhere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activatesOverOther.watch : Watch activatesOverOther where read := commonOnBoth (activatesOverOtherCases.flatMap (·.2.2)) securityCompletes

/-- Otherwise, the NAS COUNTs of the other access are not changed. -/
abbrev keepsCountsOfOther : Rule (Step securityCompletes) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.is bringsNew ∧ x.is samePlmnOnBoth ∧ x.isNot connectedElsewhere ∧ x.isNot (commandGives derivationBit) ∧ x.isNot authenticatedBefore ∧ x.concerns [zeroesElsewhere]
  demands x := x.done = false
  respected := { facts := [(bringsNew, true), (samePlmnOnBoth, true), (connectedElsewhere, false), (commandGives derivationBit, false), (authenticatedBefore, false)], deed := zeroesElsewhere, done := false }
  broken := { facts := [(bringsNew, true), (samePlmnOnBoth, true), (connectedElsewhere, false), (commandGives derivationBit, false), (authenticatedBefore, false)], deed := zeroesElsewhere, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsCountsOfOther.watch : Watch keepsCountsOfOther where read := commonOnBoth [zeroesElsewhere] securityCompletes

/-- If the UE is in 5GMM-CONNECTED mode over the other access, the AMF sends a SECURITY MODE COMMAND over it to activate the new context there. -/
abbrev sendsCommandOverOther : Rule (Step securityCompletes) where
  sources := [⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is bringsNew ∧ x.is samePlmnOnBoth ∧ x.is connectedElsewhere ∧ x.concerns [comesElsewhere securityCommandName]
  demands x := x.done = true
  respected := { facts := [(bringsNew, true), (samePlmnOnBoth, true), (connectedElsewhere, true)], deed := comesElsewhere securityCommandName, done := true }
  broken := { facts := [(bringsNew, true), (samePlmnOnBoth, true), (connectedElsewhere, true)], deed := comesElsewhere securityCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsCommandOverOther.watch : Watch sendsCommandOverOther where read := commonAbout [comesElsewhere securityCommandName] isNetwork securityCompletes

end FiveG.Nas
