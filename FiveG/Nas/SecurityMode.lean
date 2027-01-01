import FiveG.Nas.CommonReading

/-! The security mode control in the AMF (24.501 5.4.2.1, 5.4.2.2, 5.4.2.4, 5.4.2.5) and what its SECURITY MODE COMMAND contains (24.501 8.2.25). -/
namespace FiveG.Nas

/-! ## Why the AMF initiates it -/

/-- The reason, and the message that starts the procedure. -/
def maySecureCases : List StepCase :=
  [([reasonIs changeOfAlgorithms], [], [comesToSend securityCommandName]),
   ([reasonIs changeOfUplinkCount], [], [comesToSend securityCommandName]),
   ([reasonIs provisionOfEps], [], [comesToSend securityCommandName])]

/-- The network may also initiate the security mode control procedure to change the algorithms of the current context, to change the value of the uplink NAS COUNT, to provide the Selected EPS NAS security algorithms. -/
abbrev maySecure : Rule (Step reasonToSecure) where
  sources := [⟨"24.501", "5.4.2.1"⟩, ⟨"24.501", "5.4.2.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase maySecureCases
  demands x := x.done = true
  respected := { facts := [(reasonIs changeOfAlgorithms, true)], deed := comesToSend securityCommandName, done := true }
  broken := { facts := [(reasonIs changeOfAlgorithms, true)], deed := comesToSend securityCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySecure.watch : Watch maySecure where read := commonAbout (maySecureCases.flatMap (·.2.2)) isNetwork reasonToSecure

/-- The check; the command, if the algorithms were not successfully provided. -/
def checksEpsProvisionCases : List StepCase :=
  [([supportsN26, ueS1Mode], [registeredForDisasterRoaming], [performs epsCheck]),
   ([supportsN26, ueS1Mode], [registeredForDisasterRoaming, epsProvided], [comesToSend securityCommandName, comesToSend epsCommandName])]

/-- When a REGISTRATION REQUEST comes from a UE whose valid current context the AMF has, that supports S1 mode and is not registered for disaster roaming, an AMF with the N26 interface checks whether the UE got the selected EPS NAS security algorithms. If not, it sends a SECURITY MODE COMMAND with them. -/
abbrev checksEpsProvision : Rule (Step getsKnownRegistration) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase checksEpsProvisionCases
  demands x := x.done = true
  respected := { facts := [(supportsN26, true), (ueS1Mode, true), (registeredForDisasterRoaming, false)], deed := performs epsCheck, done := true }
  broken := { facts := [(supportsN26, true), (ueS1Mode, true), (registeredForDisasterRoaming, false)], deed := performs epsCheck, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksEpsProvision.watch : Watch checksEpsProvision where read := commonAbout (checksEpsProvisionCases.flatMap (·.2.2)) isNetwork getsKnownRegistration

/-- If the AMF skips the primary authentication of a UE that registers over the other access to the same PLMN, it takes the current context of the UE into use over this access. -/
abbrev takesContextOverOther : Rule (Step skipsAuthentication) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [takesIntoUse currentOverOther]
  demands x := x.done = true
  respected := { facts := [], deed := takesIntoUse currentOverOther, done := true }
  broken := { facts := [], deed := takesIntoUse currentOverOther, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesContextOverOther.watch : Watch takesContextOverOther where read := commonAbout [takesIntoUse currentOverOther] isNetwork skipsAuthentication

/-- In this case, no SECURITY MODE COMMAND is sent. -/
abbrev sendsNoCommandThen : Rule (Step skipsAuthentication) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [comesToSend securityCommandName]
  demands x := x.done = false
  respected := { facts := [], deed := comesToSend securityCommandName, done := false }
  broken := { facts := [], deed := comesToSend securityCommandName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsNoCommandThen.watch : Watch sendsNoCommandThen where read := commonAbout [comesToSend securityCommandName] isNetwork skipsAuthentication

/-! ## How the SECURITY MODE COMMAND is sent -/

/-- What the procedure is initiated for. -/
def resetsDownlinkCountCases : List StepCase :=
  [([newFrom5gAka], [], [resets downlinkCount, protects withDownlinkCount]),
   ([newFromEap], [], [resets downlinkCount, protects withDownlinkCount]),
   ([needsMapped, during aRegistration], [], [resets downlinkCount, protects withDownlinkCount])]

/-- The AMF resets the downlink NAS COUNT and uses it to protect the initial SECURITY MODE COMMAND, if this takes into use the context of a successful primary authentication or if, upon receipt of a REGISTRATION REQUEST, the AMF needs to create a mapped context. -/
abbrev resetsDownlinkCount : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase resetsDownlinkCountCases
  demands x := x.done = true
  respected := { facts := [(newFrom5gAka, true)], deed := resets downlinkCount, done := true }
  broken := { facts := [(newFrom5gAka, true)], deed := resets downlinkCount, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsDownlinkCount.watch : Watch resetsDownlinkCount where read := commonAbout (resetsDownlinkCountCases.flatMap (·.2.2)) isNetwork (sendsKind securityCommandName)

/-- The AMF integrity protects the SECURITY MODE COMMAND with the key based on the KAMF or mapped K'AMF that the ngKSI indicates, and sets the security header type to "integrity protected with new 5G NAS security context". -/
abbrev protectsCommand : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "4.4.2.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [protects withKsiKey, setsHeader newContextHeader]
  demands x := x.done = true
  respected := { facts := [], deed := protects withKsiKey, done := true }
  broken := { facts := [], deed := protects withKsiKey, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectsCommand.watch : Watch protectsCommand where read := commonAbout [protects withKsiKey, setsHeader newContextHeader] isNetwork (sendsKind securityCommandName)

/-- The AMF sends the SECURITY MODE COMMAND unciphered. -/
abbrev doesNotCipherCommand : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "4.4.2.6"⟩, ⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [protects withCiphering]
  demands x := x.done = false
  respected := { facts := [], deed := protects withCiphering, done := false }
  broken := { facts := [], deed := protects withCiphering, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotCipherCommand.watch : Watch doesNotCipherCommand where read := commonAbout [protects withCiphering] isNetwork (sendsKind securityCommandName)

/-! ## The null algorithms -/

/-- When the AMF generates a KAMF locally and selects the null algorithms. -/
def sendsNullAlgorithmsCases : List StepCase :=
  [([during emergencyRegistration], [hasValidContext], [performs localKamf, commandGives nullProtection]),
   ([during anUpdate, hasEmergency], [hasValidContext], [performs localKamf, commandGives nullProtection]),
   ([during aService, hasEmergency], [hasValidContext], [performs localKamf, commandGives nullProtection]),
   ([authenticationFailed, hasEmergency], [contextUsable], [performs localKamf, commandGives nullProtection]),
   ([authenticationFailed, establishingEmergency], [contextUsable], [performs localKamf, commandGives nullProtection])]

/-- The AMF may create a locally generated KAMF and send the SECURITY MODE COMMAND with ngKSI "000", 5G-IA0 and 5G-EA0 when it initiates the procedure during an initial registration for emergency services, or during a registration update or a service request of a UE with an emergency PDU session, and no valid context is available; or after a failed primary authentication for a UE that has or establishes such a PDU session, if a valid context cannot be used any more. -/
abbrev sendsNullAlgorithms : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase sendsNullAlgorithmsCases
  demands x := x.done = true
  respected := { facts := [(during emergencyRegistration, true), (hasValidContext, false)], deed := performs localKamf, done := true }
  broken := { facts := [(during emergencyRegistration, true), (hasValidContext, false)], deed := performs localKamf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsNullAlgorithms.watch : Watch sendsNullAlgorithms where read := commonAbout (sendsNullAlgorithmsCases.flatMap (·.2.2)) isNetwork (sendsKind securityCommandName)

/-- The only cases for a locally generated KAMF and the null algorithms. -/
def sendsNullAlgorithmsOnlyThenCases : List (List Act × List Act) :=
  [([during emergencyRegistration], [hasValidContext]),
   ([during anUpdate, hasEmergency], [hasValidContext]),
   ([during aService, hasEmergency], [hasValidContext]),
   ([authenticationFailed, hasEmergency], [contextUsable]),
   ([authenticationFailed, establishingEmergency], [contextUsable])]

/-- It does so only in these cases. -/
abbrev sendsNullAlgorithmsOnlyThen : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.outside sendsNullAlgorithmsOnlyThenCases ∧ x.concerns [performs localKamf, commandGives nullProtection]
  demands x := x.done = false
  respected := { facts := [(during emergencyRegistration, false), (during anUpdate, false), (during aService, false), (authenticationFailed, false)], deed := performs localKamf, done := false }
  broken := { facts := [(during emergencyRegistration, false), (during anUpdate, false), (during aService, false), (authenticationFailed, false)], deed := performs localKamf, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsNullAlgorithmsOnlyThen.watch : Watch sendsNullAlgorithmsOnlyThen where read := commonAbout [performs localKamf, commandGives nullProtection] isNetwork (sendsKind securityCommandName)

/-! ## What the SECURITY MODE COMMAND contains -/

/-- When the IE is included, and with which algorithms. -/
def givesEpsAlgorithmsCases : List StepCase :=
  [([needsEps, supportsN26, ueS1Mode], [], [performs epsSelection, commandGives epsIe]),
   ([commandGives nullProtection, supportsN26, ueS1Mode, during emergencyRegistration], [], [commandGives epsIe, commandGives epsNull]),
   ([commandGives nullProtection, supportsN26, ueS1Mode, during anUpdate, hasEmergency], [], [commandGives epsIe, commandGives epsNull]),
   ([commandGives nullProtection, supportsN26, ueS1Mode, during aService, hasEmergency], [], [commandGives epsIe, commandGives epsNull])]

/-- If the AMF supports the N26 interface and the UE indicated S1 mode, the SECURITY MODE COMMAND has the Selected EPS NAS security algorithms IE when the AMF needs to provide these algorithms, which it then selects, and when it sends ngKSI "000" with the null algorithms for emergency services: then they are EIA0 and EEA0. -/
abbrev givesEpsAlgorithms : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "8.2.25.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase givesEpsAlgorithmsCases
  demands x := x.done = true
  respected := { facts := [(needsEps, true), (supportsN26, true), (ueS1Mode, true)], deed := performs epsSelection, done := true }
  broken := { facts := [(needsEps, true), (supportsN26, true), (ueS1Mode, true)], deed := performs epsSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesEpsAlgorithms.watch : Watch givesEpsAlgorithms where read := commonAbout (givesEpsAlgorithmsCases.flatMap (·.2.2)) isNetwork (sendsKind securityCommandName)

/-- What is so, and the IE that the message then has. -/
def givesWhatGoesWithCases : List StepCase :=
  [([newFromEap], [], [commandGives eapSuccessIe]),
   ([commandGives eapSuccessIe], [], [commandGives abbaIe]),
   ([commandGives eapSuccessIe, servesAun3], [], [commandGives aun3KeyIe]),
   ([commandGives epsIe], [], [commandGives replayedS1])]

/-- A SECURITY MODE COMMAND that brings into use the partial native context of a successful EAP based authentication has an EAP-success message in its EAP message IE. With an EAP-success message, it has the ABBA IE and, for a 5G-RG that acts on behalf of an AUN3 device, the AUN3 device security key IE. With the Selected EPS NAS security algorithms IE, it has the Replayed S1 UE security capabilities IE. -/
abbrev givesWhatGoesWith : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "8.2.25.6"⟩, ⟨"24.501", "8.2.25.7"⟩, ⟨"24.501", "8.2.25.8"⟩, ⟨"24.501", "8.2.25.9"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase givesWhatGoesWithCases
  demands x := x.done = true
  respected := { facts := [(newFromEap, true)], deed := commandGives eapSuccessIe, done := true }
  broken := { facts := [(newFromEap, true)], deed := commandGives eapSuccessIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesWhatGoesWith.watch : Watch givesWhatGoesWith where read := commonAbout (givesWhatGoesWithCases.flatMap (·.2.2)) isNetwork (sendsKind securityCommandName)

/-- Whether the device supports the 5G key hierarchy, and the key. -/
def setsKeyOfAun3Cases : List StepCase :=
  [([commandGives eapSuccessIe, servesAun3], [aun3KeyHierarchy], [setsAun3Key masterSessionKey]),
   ([commandGives eapSuccessIe, servesAun3, aun3KeyHierarchy], [], [setsAun3Key kwagfKey])]

/-- The AUN3 device security key is the Master session key if the AUN3 device does not support the 5G key hierarchy, the KWAGF key if it does. -/
abbrev setsKeyOfAun3 : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase setsKeyOfAun3Cases
  demands x := x.done = true
  respected := { facts := [(commandGives eapSuccessIe, true), (servesAun3, true), (aun3KeyHierarchy, false)], deed := setsAun3Key masterSessionKey, done := true }
  broken := { facts := [(commandGives eapSuccessIe, true), (servesAun3, true), (aun3KeyHierarchy, false)], deed := setsAun3Key masterSessionKey, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsKeyOfAun3.watch : Watch setsKeyOfAun3 where read := commonAbout (setsKeyOfAun3Cases.flatMap (·.2.2)) isNetwork (sendsKind securityCommandName)

/-- Without an emergency PDU session; with one; the KSI value of a mapped context. -/
def indicatesContextCases : List StepCase :=
  [([during aRegistration], [hasIndicatedContext, newFrom5gAka, newFromEap, securedSince, hasEmergency, during emergencyRegistration], [commandGives mappedFlag]),
   ([during aRegistration, hasEmergency], [hasIndicatedContext, newFrom5gAka, newFromEap, securedSince], [commandGives mappedOrNull]),
   ([during aRegistration, commandGives mappedFlag], [hasIndicatedContext, newFrom5gAka, newFromEap, securedSince], [commandGives sourceKsi])]

/-- During a registration, if the AMF does not have the valid current context that the UE indicated and takes no context of a primary authentication into use, the ngKSI has the flag "mapped security context" with the KSI value of the context of the source system. For a UE with an emergency PDU session, it may instead be "000" with 5G-IA0 and 5G-EA0. -/
abbrev indicatesContext : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase indicatesContextCases
  demands x := x.done = true
  respected := { facts := [(during aRegistration, true), (hasIndicatedContext, false), (newFrom5gAka, false), (newFromEap, false), (securedSince, false), (hasEmergency, false), (during emergencyRegistration, false)], deed := commandGives mappedFlag, done := true }
  broken := { facts := [(during aRegistration, true), (hasIndicatedContext, false), (newFrom5gAka, false), (newFromEap, false), (securedSince, false), (hasEmergency, false), (during emergencyRegistration, false)], deed := commandGives mappedFlag, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesContext.watch : Watch indicatesContext where read := commonAbout (indicatesContextCases.flatMap (·.2.2)) isNetwork (sendsKind securityCommandName)

/-- While the current context is a mapped one, an AMF that needs to take the native context into use includes the ngKSI that indicates the native context. -/
abbrev indicatesNativeContext : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is currentIsMapped ∧ x.is needsNative ∧ x.concerns [commandGives nativeKsi]
  demands x := x.done = true
  respected := { facts := [(currentIsMapped, true), (needsNative, true)], deed := commandGives nativeKsi, done := true }
  broken := { facts := [(currentIsMapped, true), (needsNative, true)], deed := commandGives nativeKsi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesNativeContext.watch : Watch indicatesNativeContext where read := commonAbout [commandGives nativeKsi] isNetwork (sendsKind securityCommandName)

/-- The AMF includes the replayed security capabilities of the UE, the selected 5GS ciphering and integrity algorithms, and the ngKSI. -/
abbrev replaysCapabilities : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "4.4.2.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [commandGives replayedCapabilities, commandGives algorithmsAndKsi]
  demands x := x.done = true
  respected := { facts := [], deed := commandGives replayedCapabilities, done := true }
  broken := { facts := [], deed := commandGives replayedCapabilities, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replaysCapabilities.watch : Watch replaysCapabilities where read := commonAbout [commandGives replayedCapabilities, commandGives algorithmsAndKsi] isNetwork (sendsKind securityCommandName)

/-- When the AMF sends the SECURITY MODE COMMAND over one access to take into use the new context that was activated over the other access to the same PLMN, it includes the same ngKSI. -/
abbrev givesSameKsi : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "5.4.2.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is forOtherContext ∧ x.is samePlmnOnBoth ∧ x.concerns [commandGives sameKsi]
  demands x := x.done = true
  respected := { facts := [(forOtherContext, true), (samePlmnOnBoth, true)], deed := commandGives sameKsi, done := true }
  broken := { facts := [(forOtherContext, true), (samePlmnOnBoth, true)], deed := commandGives sameKsi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesSameKsi.watch : Watch givesSameKsi where read := commonAbout [commandGives sameKsi] isNetwork (sendsKind securityCommandName)

/-- To change the algorithms of the current context, the AMF derives the 5G NAS keys again from KAMF with the new algorithm identities, and gives these in the SECURITY MODE COMMAND. -/
abbrev rederivesKeys : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is changesAlgorithms ∧ x.concerns [performs keyRederivation, commandGives algorithmsAndKsi]
  demands x := x.done = true
  respected := { facts := [(changesAlgorithms, true)], deed := performs keyRederivation, done := true }
  broken := { facts := [(changesAlgorithms, true)], deed := performs keyRederivation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rederivesKeys.watch : Watch rederivesKeys where read := commonAbout [performs keyRederivation, commandGives algorithmsAndKsi] isNetwork (sendsKind securityCommandName)

/-- The ongoing procedure and what is wrong with its request; the horizontal key derivation. -/
def asksForRetransmissionCases : List StepCase :=
  [([during aRegistration, requestFailedCheck], [], [commandGives additionalIe, commandGives retransmissionBit]),
   ([during aRegistration, containerUndecipherable], [], [commandGives additionalIe, commandGives retransmissionBit]),
   ([during aDeregistration, requestFailedCheck], [], [commandGives additionalIe, commandGives retransmissionBit]),
   ([during aDeregistration, containerUndecipherable], [], [commandGives additionalIe, commandGives retransmissionBit]),
   ([during aService, hasEmergency, requestFailedCheck], [], [commandGives additionalIe, commandGives retransmissionBit]),
   ([derivesHorizontally], [], [commandGives additionalIe, commandGives derivationBit])]

/-- The AMF includes the Additional 5G security information IE with RINMR set to "Retransmission of the initial NAS message requested" if, during a registration or de-registration, the request did not pass the integrity check or its NAS message container cannot be deciphered, or if, during a service request of a UE with an emergency PDU session, the request did not pass the integrity check. The IE is also there when the AMF performs horizontal key derivation, to give the horizontal derivation parameter. -/
abbrev asksForRetransmission : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "8.2.25.5"⟩, ⟨"24.501", "4.4.4.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase asksForRetransmissionCases
  demands x := x.done = true
  respected := { facts := [(during aRegistration, true), (requestFailedCheck, true)], deed := commandGives additionalIe, done := true }
  broken := { facts := [(during aRegistration, true), (requestFailedCheck, true)], deed := commandGives additionalIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksForRetransmission.watch : Watch asksForRetransmission where read := commonAbout (asksForRetransmissionCases.flatMap (·.2.2)) isNetwork (sendsKind securityCommandName)

/-- The AMF may request the UE to include its IMEISV in the SECURITY MODE COMPLETE. -/
abbrev mayAskForImeisv : Rule (Step (sendsKind securityCommandName)) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "8.2.25.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.concerns [commandGives imeisvRequest]
  demands x := x.done = true
  respected := { facts := [], deed := commandGives imeisvRequest, done := true }
  broken := { facts := [], deed := commandGives imeisvRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskForImeisv.watch : Watch mayAskForImeisv where read := commonAbout [commandGives imeisvRequest] isNetwork (sendsKind securityCommandName)

/-! ## The answer of the UE -/

/-- The AMF completes the ongoing procedure of the UE, and considers the message in the NAS message container as the one that triggered it. -/
def completesWith (kind : String) : Act := { verb := "completes the ongoing procedure considering as the message that triggered it the one in the NAS message container", name := kind }

/-- The message in the container. -/
def completesWithContainedCases : List StepCase :=
  [([containerHolds registrationRequestName], [], [completesWith registrationRequestName]),
   ([containerHolds ueRequestName], [], [completesWith ueRequestName]),
   ([containerHolds serviceRequestName], [], [completesWith serviceRequestName]),
   ([containerHolds controlPlaneRequestName], [], [completesWith controlPlaneRequestName])]

/-- If the NAS message container of the SECURITY MODE COMPLETE holds a REGISTRATION REQUEST, DEREGISTRATION REQUEST, SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST, the AMF completes the ongoing procedure considering this message as the one that triggered it. -/
abbrev completesWithContained : Rule (Step (gets securityCompleteName)) where
  sources := [⟨"24.501", "5.4.2.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase completesWithContainedCases
  demands x := x.done = true
  respected := { facts := [(containerHolds registrationRequestName, true)], deed := completesWith registrationRequestName, done := true }
  broken := { facts := [(containerHolds registrationRequestName, true)], deed := completesWith registrationRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completesWithContained.watch : Watch completesWithContained where read := commonAbout (completesWithContainedCases.flatMap (·.2.2)) isNetwork (gets securityCompleteName)

/-- If the NAS message container holds a REGISTRATION REQUEST whose 5GMM capability indicates S1 mode and the AMF supports the N26 interface, the AMF initiates another security mode control procedure to provide the selected EPS NAS security algorithms. -/
abbrev initiatesSecondControl : Rule (Step (gets securityCompleteName)) where
  sources := [⟨"24.501", "5.4.2.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (containerHolds registrationRequestName) ∧ x.is containedS1 ∧ x.is supportsN26 ∧ x.concerns [comesToSend securityCommandName, comesToSend epsCommandName]
  demands x := x.done = true
  respected := { facts := [(containerHolds registrationRequestName, true), (containedS1, true), (supportsN26, true)], deed := comesToSend securityCommandName, done := true }
  broken := { facts := [(containerHolds registrationRequestName, true), (containedS1, true), (supportsN26, true)], deed := comesToSend securityCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initiatesSecondControl.watch : Watch initiatesSecondControl where read := commonAbout [comesToSend securityCommandName, comesToSend epsCommandName] isNetwork (gets securityCompleteName)

/-- This second procedure should be initiated as part of the 5GMM common procedures of the ongoing registration procedure. -/
abbrev shouldInitiateSecondSoon : Rule (Step (gets securityCompleteName)) where
  sources := [⟨"24.501", "5.4.2.4"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.is (containerHolds registrationRequestName) ∧ x.is containedS1 ∧ x.is supportsN26 ∧ x.concerns [secondDuringRegistration]
  demands x := x.done = true
  respected := { facts := [(containerHolds registrationRequestName, true), (containedS1, true), (supportsN26, true)], deed := secondDuringRegistration, done := true }
  broken := { facts := [(containerHolds registrationRequestName, true), (containedS1, true), (supportsN26, true)], deed := secondDuringRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldInitiateSecondSoon.watch : Watch shouldInitiateSecondSoon where read := commonAbout [secondDuringRegistration] isNetwork (gets securityCompleteName)

/-- Upon receipt of the SECURITY MODE REJECT, the AMF aborts the ongoing procedure that triggered the security mode control. -/
abbrev abortsTrigger : Rule (Step (gets securityRejectName)) where
  sources := [⟨"24.501", "5.4.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [aborts triggerProcedure]
  demands x := x.done = true
  respected := { facts := [], deed := aborts triggerProcedure, done := true }
  broken := { facts := [], deed := aborts triggerProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsTrigger.watch : Watch abortsTrigger where read := commonAbout [aborts triggerProcedure] isNetwork (gets securityRejectName)

end FiveG.Nas
