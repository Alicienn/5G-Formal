import FiveG.Nas.Subjects
import FiveG.Nas.SecurityMode
import FiveG.Nas.SecurityModeUe
import FiveG.Nas.CommonProcedures
import FiveG.Nas.Identification
import FiveG.Nas.SliceAuthentication
import FiveG.Nas.CommonMessages
import FiveG.Nas.ConfigurationAccepted

/-! The subjects of the security mode control, of the identification, of the 5GMM status and of the network slice-specific authentication and authorization (24.501 5.4.2, 5.4.3, 5.4.6, 5.4.7, 8.2.21, 8.2.22, 8.2.25 to 8.2.29, 8.2.31 to 8.2.33): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas

/-- An AMF that initiates the security mode control for each reason, with each optional IE, and gets each answer; the null algorithms for emergency services. -/
def securityNetworkScenario : List Event :=
  story 1000 "AMF1" (know [isNetwork, newFrom5gAka, needsEps, supportsN26] ++ lack [hasIndicatedContext, authenticationFailed]
    ++ on (receives .gpp (registrationRequest 1 suciExample (tlv 0x10 [1] ++ tlv 0x2e [0xe0, 0xe0]))) [resets downlinkCount, performs epsSelection, sends .gpp (securityCommand 0x11 1 ([0xe1] ++ [0x57, 0x11] ++ tlv 0x19 [0xe0, 0xe0])), protects withDownlinkCount, protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf]
    ++ lack [newFrom5gAka, needsEps]
    ++ on (receives .gpp (securityComplete (tlvE 0x71 (registrationRequest 1 suciExample (tlv 0x10 [1] ++ tlv 0x2e [0xe0, 0xe0]))))) [completesWith registrationRequestName, stops t3560, performs epsSelection, sends .gpp (securityCommand 0x11 1 ([0x57, 0x11] ++ tlv 0x19 [0xe0, 0xe0])), protects withSelected, protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf]
    ++ on (receives .gpp (securityComplete)) [stops t3560, sends .gpp (registrationAccept 1), protects withSelected] ++ ends)
  ++ story 2000 "AMF2" (know [isNetwork, newFromEap, servesAun3] ++ lack [aun3KeyHierarchy]
    ++ on (receives .gpp (registrationRequest 1 suciExample (tlv 0x2e [0xe0, 0xe0]))) [resets downlinkCount, setsAun3Key masterSessionKey, sends .gpp (securityCommand 0x11 1 (tlvE 0x78 (eapMessage 3) ++ tlv 0x38 [0, 0] ++ tlv 0x55 (List.replicate 64 1))), protects withDownlinkCount, protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 3000 "AMF3" (know [isNetwork, newFromEap, servesAun3, aun3KeyHierarchy]
    ++ on (receives .gpp (registrationRequest 1 suciExample (tlv 0x2e [0xe0, 0xe0]))) [resets downlinkCount, setsAun3Key kwagfKey, sends .gpp (securityCommand 0x11 1 (tlvE 0x78 (eapMessage 3) ++ tlv 0x38 [0, 0] ++ tlv 0x55 (List.replicate 34 1))), protects withDownlinkCount, protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 4000 "AMF4" (know [isNetwork, needsMapped, sourceKsiIs 9] ++ lack [hasIndicatedContext]
    ++ on (receives .gpp (registrationRequest 2 suciExample (tlv 0x2e [0xe0, 0xe0]))) [resets downlinkCount, sends .gpp (securityCommand 0x11 9), protects withDownlinkCount, protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf]
    ++ on (receives .gpp (securityReject 24)) [stops t3560, aborts triggerProcedure, sends .gpp (otherMessage 0x44 [111])] ++ ends)
  ++ story 5000 "AMF5" (know [isNetwork, supportsN26] ++ lack [hasValidContext, hasIndicatedContext]
    ++ on (receives .gpp (registrationRequest 4 suciExample (tlv 0x10 [1] ++ tlv 0x2e [0xe0, 0xe0]))) [performs localKamf, sends .gpp (securityCommand 0x00 0 ([0x57, 0x00] ++ tlv 0x19 [0xe0, 0xe0])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering] ++ ends)
  ++ story 6000 "AMF6" (know [isNetwork, supportsN26] ++ lack [hasValidContext, hasIndicatedContext]
    ++ know ([emergencySession].map (·.of (session 5)))
    ++ on (receives .gpp (registrationRequest 2 suciExample (tlv 0x10 [1] ++ tlv 0x2e [0xe0, 0xe0]))) [performs localKamf, sends .gpp (securityCommand 0x00 0 ([0x57, 0x00] ++ tlv 0x19 [0xe0, 0xe0])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering] ++ ends)
  ++ story 7000 "AMF7" (know [isNetwork, supportsN26, ueS1Mode, requestFailedCheck] ++ lack [hasValidContext]
    ++ know ([emergencySession].map (·.of (session 5)))
    ++ on (receives .gpp (serviceRequest 0)) [performs localKamf, sends .gpp (securityCommand 0x00 0 ([0x57, 0x00] ++ tlv 0x19 [0xe0, 0xe0] ++ tlv 0x36 [2])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering] ++ ends)
  ++ story 8000 "AMF8" (know [isNetwork, authenticationFailed, establishingEmergency] ++ lack [contextUsable]
    ++ on (isToInitiate securityModeControl) [performs localKamf, sends .gpp (securityCommand 0x00 0), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering] ++ ends)
  ++ story 9000 "AMF9" (know [isNetwork, requestFailedCheck, hasIndicatedContext]
    ++ on (receives .gpp (registrationRequest 2 suciExample (tlv 0x2e [0xe0, 0xe0]))) [sends .gpp (securityCommand 0x11 1 (tlv 0x36 [2])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 10000 "AMF10" (know [isNetwork, containerUndecipherable, hasValidContext]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [sends .gpp (securityCommand 0x11 1 (tlv 0x36 [2])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf]
    ++ on (receives .gpp (securityComplete (tlvE 0x71 (ueRequest false [.gpp] 0 gutiExample)))) [stops t3560, completesWith ueRequestName, sends .gpp (networkAccept)] ++ ends)
  ++ story 11000 "AMF11" (know [isNetwork, hasValidContext]
    ++ on (receives .gpp (serviceRequest 0)) [sends .gpp (securityCommand 0x11 1), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf]
    ++ on (receives .gpp (securityComplete (tlvE 0x71 (serviceRequest 0)))) [stops t3560, completesWith serviceRequestName, sends .gpp (serviceAccept)] ++ ends)
  ++ story 12000 "AMF12" (know [isNetwork, hasValidContext]
    ++ on (receives .gpp (controlPlaneRequest 0)) [sends .gpp (securityCommand 0x11 1), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf]
    ++ on (receives .gpp (securityComplete (tlvE 0x71 (controlPlaneRequest 0)))) [stops t3560, completesWith controlPlaneRequestName, sends .gpp (serviceAccept)] ++ ends)
  ++ story 13000 "AMF13" (know [isNetwork, changesAlgorithms, currentIsMapped, needsNative, nativeKsiIs 1]
    ++ on (hasReasonToSecure changeOfAlgorithms) [performs keyRederivation, sends .gpp (securityCommand 0x21 1), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 14000 "AMF14" (know [isNetwork, derivesHorizontally]
    ++ on (hasReasonToSecure changeOfUplinkCount) [sends .gpp (securityCommand 0x11 1 (tlv 0x36 [1])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 15000 "AMF15" (know [isNetwork, needsEps, supportsN26, ueS1Mode]
    ++ on (hasReasonToSecure provisionOfEps) [performs epsSelection, sends .gpp (securityCommand 0x11 1 ([0x57, 0x11] ++ tlv 0x19 [0xe0, 0xe0])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 16000 "AMF16" (know [isNetwork, hasIndicatedContext, supportsN26, needsEps] ++ lack [epsProvided, registeredForDisasterRoaming]
    ++ on (receives .gpp (registrationRequest 2 suciExample (tlv 0x10 [1] ++ tlv 0x2e [0xe0, 0xe0]))) [performs epsCheck, performs epsSelection, sends .gpp (securityCommand 0x11 1 ([0x57, 0x11] ++ tlv 0x19 [0xe0, 0xe0])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 17000 "AMF17" (know [isNetwork, samePlmnOnBoth]
    ++ on (skipsAuthentication) [takesIntoUse currentOverOther]
    ++ ends
    ++ know [forOtherContext, bringsNew, connected .non]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 2), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf]
    ++ on (receives .gpp (securityComplete)) [stops t3560, sends .non (securityCommand 0x11 2), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 18000 "AMF18" (know [isNetwork, containerUndecipherable, hasIndicatedContext]
    ++ on (receives .gpp (registrationRequest 2 suciExample (tlv 0x2e [0xe0, 0xe0]))) [sends .gpp (securityCommand 0x11 1 (tlv 0x36 [2])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 19000 "AMF19" (know [isNetwork, requestFailedCheck, hasValidContext]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [sends .gpp (securityCommand 0x11 1 (tlv 0x36 [2])), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering, performs localKamf] ++ ends)
  ++ story 20000 "AMF20" (know [isNetwork, authenticationFailed] ++ lack [contextUsable]
    ++ know ([emergencySession].map (·.of (session 5)))
    ++ on (isToInitiate securityModeControl) [performs localKamf, sends .gpp (securityCommand 0x00 0), protects withKsiKey, setsHeader newContextHeader, starts t3560] [protects withCiphering] ++ ends)

def securityNetworkSubject : Subject where
  title := "NAS: security mode control, what the AMF does"
  members := [⟨maySecure.watch⟩, ⟨checksEpsProvision.watch⟩, ⟨takesContextOverOther.watch⟩, ⟨sendsNoCommandThen.watch⟩, ⟨resetsDownlinkCount.watch⟩, ⟨protectsCommand.watch⟩,
    ⟨doesNotCipherCommand.watch⟩, ⟨sendsNullAlgorithms.watch⟩, ⟨sendsNullAlgorithmsOnlyThen.watch⟩, ⟨givesEpsAlgorithms.watch⟩, ⟨givesWhatGoesWith.watch⟩, ⟨setsKeyOfAun3.watch⟩,
    ⟨indicatesContext.watch⟩, ⟨indicatesNativeContext.watch⟩, ⟨replaysCapabilities.watch⟩, ⟨givesSameKsi.watch⟩, ⟨rederivesKeys.watch⟩, ⟨asksForRetransmission.watch⟩,
    ⟨mayAskForImeisv.watch⟩, ⟨completesWithContained.watch⟩, ⟨initiatesSecondControl.watch⟩, ⟨shouldInitiateSecondSoon.watch⟩, ⟨abortsTrigger.watch⟩, ⟨sendsCommandOverOther.watch⟩]
  scenario := securityNetworkScenario
  together := Or.inr (by decide +kernel)

/-- UEs that accept a SECURITY MODE COMMAND for each kind of context, and UEs that reject it; one that comes from S1 mode; an AMF with a UE registered over both accesses. -/
def securityUeScenario : List Event :=
  story 1000 "UE1" (know [isUe, newFromEap, canAccept, bringsNew, countZero, integrityProtected] ++ lack [hadContext]
    ++ [(.deed, sends .gpp (registrationRequest 1 suciExample))]
    ++ on (receives .gpp (securityCommand 0x11 1 ([0xe1] ++ tlvE 0x78 (eapMessage 3) ++ tlv 0x38 [0, 0]))) [performs integrityCheck, performs capabilityCheck, performs eapSuccessHandling, takesIntoUse indicatedContext, resets uplinkCount, setsDownlinkCount toZero, sends .gpp (securityComplete (tlvE 0x77 imeisvExample ++ tlvE 0x71 (registrationRequest 1 suciExample))), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader]
    ++ on (receives .gpp (registrationAccept 1)) [sends .gpp (otherMessage 0x43), protects withSelected] ++ ends)
  ++ story 2000 "UE2" (know [isUe, newFrom5gAka, canAccept, bringsNew, supportsNon3gppNas, hadContext, samePlmnOnBoth] ++ lack [supports3gppAccess, countZero, connected .non]
    ++ on (receives .gpp (securityCommand 0x11 1 ([0xe1]))) [performs integrityCheck, performs capabilityCheck, deletes kausf, deletes kseaf, considersNewValid kausf, considersNewValid kseaf, resets sorCounter, resets upuCounter, stores kausf, stores kseaf, stores sorCounter, stores upuCounter, takesIntoUse indicatedContext, resets uplinkCount, setsDownlinkCount toUsed, sends .gpp (securityComplete (tlvE 0x78 eui64Example)), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader, activatesElsewhere, zeroesElsewhere]
    ++ on (verifiesContainer) [performs verificationWithNew] ++ ends)
  ++ story 3000 "UE3" (know [isUe, canAccept, bringsNew, countZero, hadContext, samePlmnOnBoth] ++ lack [matchesMapped, connected .non]
    ++ on (receives .gpp (securityCommand 0x11 9 (tlv 0x36 [1]))) [performs integrityCheck, performs capabilityCheck, performs ksiCheck, performs horizontalDerivation, zeroesBothCounts, takesIntoUse indicatedContext, resets uplinkCount, setsDownlinkCount toZero, sends .gpp (securityComplete), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader, activatesElsewhere, zeroesElsewhere] ++ ends)
  ++ story 4000 "UE4" (know [isUe, canAccept, matchesMapped, singleRegistration, hadContext]
    ++ on (receives .gpp (securityCommand 0x11 9 ([0x57, 0x11] ++ tlv 0x19 [0xe0, 0xe0]))) [performs integrityCheck, performs capabilityCheck, performs ksiCheck, takesIntoUse indicatedContext, uses epsAlgorithms, ignores replayedS1, sends .gpp (securityComplete), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] [performs mappedGeneration] ++ ends)
  ++ story 5000 "UE5" (know [isUe, canAccept, bringsNew, countZero, hadContext, samePlmnOnBoth] ++ lack [matchesMapped, connected .non]
    ++ on (receives .gpp (securityCommand 0x11 9)) [performs integrityCheck, performs capabilityCheck, performs ksiCheck, takesIntoUse indicatedContext, resets uplinkCount, setsDownlinkCount toZero, sends .gpp (securityComplete), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader, activatesElsewhere] [zeroesElsewhere] ++ ends)
  ++ story 6000 "UE6" (know [isUe, canAccept, matchesNonCurrent, currentIsMapped, hadContext]
    ++ on (receives .gpp (securityCommand 0x11 1)) [performs integrityCheck, performs capabilityCheck, takesIntoUse indicatedContext, takesIntoUse nonCurrentNative, deletes mappedContext, sends .gpp (securityComplete), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 7000 "UE7" (know [isUe, canAccept, registeredForEmergency, hadContext]
    ++ [(.deed, sends .gpp (registrationRequest 4 suciExample))]
    ++ on (receives .gpp (securityCommand 0x00 0)) [performs integrityCheck, performs capabilityCheck, performs localKamf, takesIntoUse indicatedContext, takesIntoUse localContext, deletes existingContext, sends .gpp (securityComplete), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 8000 "UE8" (know [isUe, capabilitiesAltered, hadContext] ++ lack [canAccept]
    ++ on (receives .gpp (securityCommand 0x11 1)) [performs integrityCheck, performs capabilityCheck, sends .gpp (securityReject 23), protects withFormer]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), protects withFormer] ++ ends)
  ++ story 9000 "UE9" (know [isUe, hadContext] ++ lack [canAccept, integrityProtected]
    ++ on (receives .gpp (securityCommand 0x11 1)) [performs integrityCheck, performs capabilityCheck, sends .gpp (securityReject 24), protects withFormer] ++ ends)
  ++ story 10000 "UE10" (know [isUe, canAccept, withoutImei, hadContext]
    ++ on (receives .gpp (securityCommand 0x11 1 ([0xe1]))) [performs integrityCheck, performs capabilityCheck, takesIntoUse indicatedContext, sends .gpp (securityComplete (tlvE 0x78 macExample)), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 11000 "UE11" (know [isUe, canAccept, hadContext]
    ++ [(.deed, sends .gpp (controlPlaneRequest 0 (tlv 0x40 [0x20, 0] ++ tlv 0x25 [0x20, 0])))]
    ++ on (receives .gpp (securityCommand 0x11 1 (tlv 0x36 [2]))) [performs integrityCheck, performs capabilityCheck, takesIntoUse indicatedContext, sends .gpp (securityComplete (tlvE 0x71 (controlPlaneRequest 0 (tlv 0x40 [0x20, 0])))), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 12000 "UE12" (know [isUe, hadContext, foundEutra, nowInS1, singleRegistration] ++ lack [canAccept]
    ++ [(.deed, sends .gpp (serviceRequest 4))]
    ++ on (receives .gpp (securityCommand 0x11 1)) [performs integrityCheck, performs capabilityCheck, sends .gpp (securityReject 24), protects withFormer, aborts serviceProcedure, stops t3517, performs n1Release, performs resourceRelease, enters registeredState, performs eutraCellSelection, performs eutraProcedures, disablesN1 .gpp] ++ ends)
  ++ story 13000 "UE13" (know [isUe, hadContext, updateForFallback, foundEutra, nowInS1, singleRegistration] ++ lack [canAccept]
    ++ [(.deed, sends .gpp (registrationRequest 2 suciExample))]
    ++ on (receives .gpp (securityCommand 0x11 1)) [performs integrityCheck, performs capabilityCheck, sends .gpp (securityReject 24), protects withFormer, aborts registrationProcedure, stops t3510, performs n1Release, performs updateResourceRelease, enters registeredState, performs eutraCellSelection, performs eutraProcedures, disablesN1 .gpp] ++ ends)
  ++ story 14000 "UE14" (know [isUe, singleRegistration, networkSupportsN26]
    ++ on (arrivesFromS1) [setsEpsFromMme] ++ ends)
  ++ story 15000 "UE15" (know [isUe, hadContext] ++ lack [canAccept]
    ++ on (receives .gpp (securityCommand 0x10 1)) [performs integrityCheck, performs capabilityCheck, sends .gpp (securityReject 24), protects withFormer] ++ ends)
  ++ story 16000 "UE16" (know [isUe, canAccept, hadContext]
    ++ know ([emergencySession].map (·.of (session 5)))
    ++ [(.deed, sends .gpp (registrationRequest 2 suciExample))]
    ++ on (receives .gpp (securityCommand 0x00 0)) [performs integrityCheck, performs capabilityCheck, performs localKamf, takesIntoUse indicatedContext, takesIntoUse localContext, deletes existingContext, sends .gpp (securityComplete), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 17000 "UE17" (know [isUe, canAccept, hadContext]
    ++ know ([emergencySession].map (·.of (session 5)))
    ++ [(.deed, sends .gpp (serviceRequest 1))]
    ++ on (receives .gpp (securityCommand 0x00 0)) [performs integrityCheck, performs capabilityCheck, performs localKamf, takesIntoUse indicatedContext, takesIntoUse localContext, deletes existingContext, sends .gpp (securityComplete), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 18000 "UE18" (know [isUe, canAccept, hadContext, justAuthenticated]
    ++ know ([emergencySession].map (·.of (session 5)))
    ++ on (receives .gpp (securityCommand 0x00 0)) [performs integrityCheck, performs capabilityCheck, performs localKamf, takesIntoUse indicatedContext, takesIntoUse localContext, deletes existingContext, sends .gpp (securityComplete), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 19000 "UE19" (know [isUe, canAccept, hadContext, justAuthenticated, establishingEmergency]
    ++ on (receives .gpp (securityCommand 0x00 0)) [performs integrityCheck, performs capabilityCheck, performs localKamf, takesIntoUse indicatedContext, takesIntoUse localContext, deletes existingContext, sends .gpp (securityComplete), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 20000 "UE20" (know [isUe, canAccept, hadContext, actsForFnRg]
    ++ on (receives .gpp (securityCommand 0x00 0 ([0xe1]))) [takesIntoUse indicatedContext, takesIntoUse localContext, deletes existingContext, sends .gpp (securityComplete (tlvE 0x78 macExample)), performs integrityCheck, performs capabilityCheck, protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 21000 "UE21" (know [isUe, canAccept, hadContext, actsForN5gc]
    ++ on (receives .gpp (securityCommand 0x00 0 ([0xe1]))) [takesIntoUse indicatedContext, takesIntoUse localContext, deletes existingContext, sends .gpp (securityComplete (tlvE 0x78 macExample)), performs integrityCheck, performs capabilityCheck, protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 22000 "UE22" (know [isUe, canAccept, hadContext, actsForAun3]
    ++ on (receives .gpp (securityCommand 0x00 0 ([0xe1]))) [takesIntoUse indicatedContext, takesIntoUse localContext, deletes existingContext, sends .gpp (securityComplete (tlvE 0x78 macExample)), performs integrityCheck, performs capabilityCheck, protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 23000 "UE23" (know [isUe, canAccept, hadContext]
    ++ [(.deed, sends .gpp (registrationRequest 2 suciExample))]
    ++ on (receives .gpp (securityCommand 0x11 1 (tlv 0x36 [2]))) [performs integrityCheck, performs capabilityCheck, takesIntoUse indicatedContext, sends .gpp (securityComplete (tlvE 0x71 (registrationRequest 2 suciExample))), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 24000 "UE24" (know [isUe, canAccept, hadContext]
    ++ [(.deed, sends .gpp (ueRequest false [.gpp] 0 gutiExample))]
    ++ on (receives .gpp (securityCommand 0x11 1 (tlv 0x36 [2]))) [performs integrityCheck, performs capabilityCheck, takesIntoUse indicatedContext, sends .gpp (securityComplete (tlvE 0x71 (ueRequest false [.gpp] 0 gutiExample))), protects withKsiKey, protects withKsiCiphering, setsHeader newCipheredHeader] ++ ends)
  ++ story 30000 "AMF1" (know [isNetwork, bringsNew, samePlmnOnBoth, newFrom5gAka] ++ lack [connected .non]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1)]
    ++ on (receives .gpp (securityComplete)) [activatesElsewhere, zeroesElsewhere, sends .gpp (registrationAccept 1), protects withSelected] ++ ends)

def securityUeSubject : Subject where
  title := "NAS: security mode control, what the UE does"
  members := [⟨checksCommand.watch⟩, ⟨answersCommand.watch⟩, ⟨answersCommandOnlySo.watch⟩, ⟨processesNullCommand.watch⟩, ⟨derivesLocalContext.watch⟩, ⟨handlesEapSuccess.watch⟩,
    ⟨takesContext.watch⟩, ⟨ignoresReplayedS1.watch⟩, ⟨resetsUplinkCount.watch⟩, ⟨setsDownlink.watch⟩, ⟨derivesNewKamf.watch⟩, ⟨doesNotRegenerate.watch⟩, ⟨renewsKausf.watch⟩,
    ⟨verifiesWithKausf.watch⟩, ⟨usesEpsAlgorithms.watch⟩, ⟨keepsEpsOfMme.watch⟩, ⟨protectsComplete.watch⟩, ⟨givesItsIdentity.watch⟩, ⟨returnsRequest.watch⟩, ⟨returnsOnlyCleartext.watch⟩,
    ⟨mayReturnUplinkStatus.watch⟩, ⟨givesMismatch.watch⟩, ⟨mayGiveRejectCauses.watch⟩, ⟨fallsBackToEutra.watch⟩, ⟨usesSelectedAlgorithms.watch⟩, ⟨activatesOverOther.watch⟩,
    ⟨keepsCountsOfOther.watch⟩]
  scenario := securityUeScenario
  together := Or.inr (by decide +kernel)

/-- The network with each common procedure, answered, lost, or overtaken by each message of the UE; the UE when its answer is lost. -/
def commonProceduresScenario : List Event :=
  story 100 "AMF1" (know [isNetwork]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (receives .gpp (securityComplete)) [stops t3560] ++ ends)
  ++ story 200 "AMF2" (know [isNetwork]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (receives .gpp (securityReject 24)) [stops t3560] ++ ends)
  ++ story 300 "AMF3" (know [isNetwork]
    ++ on (isToInitiate identificationProcedure) [sends .gpp (identityRequest 1), starts t3570]
    ++ on (receives .gpp (identityResponse suciExample)) [stops t3570] ++ ends)
  ++ story 400 "AMF4" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (receives .gpp (nssaaComplete [1] (eapMessage 2))) [(stops t3575).of [1]] ++ ends)
  ++ story 500 "AMF5" (know [isNetwork]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (receives .gpp (registrationRequest 1 suciExample)) [aborts securityModeControl, continues registrationProcedure] ++ ends)
  ++ story 600 "AMF6" (know [isNetwork]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (receives .gpp (serviceRequest 0)) [aborts securityModeControl, continues serviceProcedure] ++ ends)
  ++ story 700 "AMF7" (know [isNetwork]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [aborts securityModeControl, continues ueDeregistration] ++ ends)
  ++ story 800 "AMF8" (know [isNetwork]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (receives .gpp (ueRequest true [.gpp] 0 gutiExample)) [continues securityModeControl, continues ueDeregistration] [aborts securityModeControl] ++ ends)
  ++ story 900 "AMF9" (know [isNetwork]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (receives .gpp (otherMessage 0x67 [1, 0, 0])) [continues securityModeControl, continues otherProcedure] [aborts securityModeControl] ++ ends)
  ++ story 1000 "AMF10" (know [isNetwork]
    ++ on (isToInitiate identificationProcedure) [sends .gpp (identityRequest 1), starts t3570]
    ++ on (receives .gpp (ueRequest true [.gpp] 0 gutiExample)) [aborts identificationProcedure, continues ueDeregistration] ++ ends)
  ++ story 1100 "AMF11" (know [isNetwork]
    ++ on (isToInitiate identificationProcedure) [sends .gpp (identityRequest 1), starts t3570]
    ++ on (receives .gpp (registrationRequest 2 suciExample)) [continues identificationProcedure, continues registrationProcedure] [aborts identificationProcedure] ++ ends)
  ++ story 1200 "AMF12" (know [isNetwork]
    ++ on (isToInitiate identificationProcedure) [sends .gpp (identityRequest 1), starts t3570]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [continues identificationProcedure, continues ueDeregistration] [aborts identificationProcedure] ++ ends)
  ++ story 1300 "AMF13" (know [isNetwork]
    ++ on (isToInitiate identificationProcedure) [sends .gpp (identityRequest 1), starts t3570]
    ++ on (receives .gpp (registrationRequest 1 suciExample)) [continues newRegistration] ++ ends)
  ++ story 1400 "AMF14" (know [isNetwork]
    ++ on (receives .gpp (registrationRequest 1 suciExample)) []
    ++ on (isToInitiate identificationProcedure) [sends .gpp (identityRequest 1), starts t3570]
    ++ on (receives .gpp (registrationRequest 1 suciExample (tlv 0x10 [1]))) [continues newRegistration] ++ ends)
  ++ story 1500 "AMF15" (know [isNetwork]
    ++ on (receives .gpp (registrationRequest 1 suciExample)) []
    ++ on (isToInitiate identificationProcedure) [sends .gpp (identityRequest 1), starts t3570]
    ++ on (receives .gpp (registrationRequest 1 suciExample)) [] [continues newRegistration] ++ ends)
  ++ story 1600 "AMF16" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [(aborts nssaaProcedure).of [1], continues ueDeregistration, (laterInitiates nssaaProcedure).of [1]] ++ ends)
  ++ story 1700 "AMF17" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (receives .gpp (serviceRequest 0 (tlv 0x29 [1]))) [(aborts nssaaProcedure).of [1], continues serviceProcedure] ++ ends)
  ++ story 1800 "AMF18" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (receives .gpp (registrationRequest 2 suciExample (tlv 0x3c [8, 0, 1, 0]))) [(aborts nssaaProcedure).of [1], continues registrationProcedure] ++ ends)
  ++ story 1900 "AMF19" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (receives .gpp (registrationRequest 2 suciExample (tlv 0x29 [1]))) [(aborts nssaaProcedure).of [1], continues registrationProcedure] ++ ends)
  ++ story 2000 "AMF20" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (receives .gpp (ueRequest false [.non] 0 gutiExample)) [(continues nssaaProcedure).of [1], continues ueDeregistration] [(aborts nssaaProcedure).of [1]] ++ ends)
  ++ story 2100 "AMF21" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (receives .gpp (serviceRequest 0)) [(continues nssaaProcedure).of [1], continues serviceProcedure] [(aborts nssaaProcedure).of [1]] ++ ends)
  ++ story 2200 "AMF22" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (receives .gpp (registrationRequest 2 suciExample)) [(continues nssaaProcedure).of [1], continues registrationProcedure] [(aborts nssaaProcedure).of [1]] ++ ends)
  ++ story 2300 "AMF23" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (receives .gpp (registrationRequest 2 suciExample (tlv 0x3c [24, 0, 1, 0, 0, 1, 0]))) [(continues nssaaProcedure).of [1], continues registrationProcedure] [(aborts nssaaProcedure).of [1]] ++ ends)
  ++ story 2400 "AMF24" (know [isNetwork]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (lowerLayerFailure) [aborts securityModeControl] ++ ends)
  ++ story 2500 "AMF25" (know [isNetwork]
    ++ on (isToInitiate identificationProcedure) [sends .gpp (identityRequest 1), starts t3570]
    ++ on (lowerLayerFailure) [aborts anyProcedure] ++ ends)
  ++ story 2600 "AMF26" (know [isNetwork, undelivered securityCommandName, targetInTaiList]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (handoverCompleted) [sends .gpp (securityCommand 0x11 1)] ++ ends)
  ++ story 2700 "AMF27" (know [isNetwork, undelivered nssaaCommandName, connectionExists]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (handoverFailed) [sends .gpp (nssaaCommand [1] (eapMessage 1))] ++ ends)
  ++ story 2800 "AMF28" (know [isNetwork, undelivered securityCommandName, connectionExists]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (handoverFailed) [sends .gpp (securityCommand 0x11 1)] ++ ends)
  ++ story 2900 "AMF29" (know [isNetwork, undelivered nssaaCommandName, targetInTaiList]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on (handoverCompleted) [sends .gpp (nssaaCommand [1] (eapMessage 1))] ++ ends)
  ++ story 10000 "UE1" (know [isUe]
    ++ [(.deed, sends .gpp (registrationRequest 1 suciExample))]
    ++ on (receives .gpp (securityCommand 0x11 1)) []
    ++ on (securityAnswerLost) [aborts securityModeControl, sends .gpp (registrationRequest 1 suciExample)] ++ ends)
  ++ story 20000 "UE2" (know [isUe, taiChanged] ++ lack [inTaiList]
    ++ [(.deed, sends .gpp (serviceRequest 0))]
    ++ on (receives .gpp (securityCommand 0x11 1)) []
    ++ on (securityAnswerLost) [aborts securityModeControl, sends .gpp (registrationRequest 2 suciExample)] ++ ends)
  ++ story 30000 "UE3" (know [isUe, taiChanged, inTaiList]
    ++ [(.deed, sends .gpp (serviceRequest 0))]
    ++ on (receives .gpp (securityCommand 0x11 1)) []
    ++ on (securityAnswerLost) [aborts securityModeControl, rerunsTrigger] ++ ends)
  ++ story 40000 "UE4" (know [isUe] ++ lack [taiChanged]
    ++ [(.deed, sends .gpp (serviceRequest 0))]
    ++ on (receives .gpp (securityCommand 0x11 1)) []
    ++ on (securityAnswerLost) [aborts securityModeControl, rerunsTrigger] ++ ends)
  ++ story 50000 "UE5" (know [isUe]
    ++ [(.deed, sends .gpp (registrationRequest 1 suciExample))]
    ++ on (receives .gpp (identityRequest 1)) []
    ++ on (identityAnswerLost) [sends .gpp (registrationRequest 1 suciExample)] ++ ends)
  ++ story 60000 "UE6" (know [isUe, taiChanged, stillRegistered] ++ lack [inTaiList]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) []
    ++ on (nssaaAnswerLost) [(aborts nssaaProcedure).of [1], sends .gpp (registrationRequest 2 suciExample)] ++ ends)
  ++ story 70000 "UE7" (know [isUe, taiChanged] ++ lack [inTaiList, stillRegistered]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) []
    ++ on (nssaaAnswerLost) [(aborts nssaaProcedure).of [1], sends .gpp (registrationRequest 1 suciExample)] ++ ends)
  ++ story 80000 "UE8" (know [isUe] ++ lack [taiChanged]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) []
    ++ on (nssaaAnswerLost) [rerunsTrigger] ++ ends)

def commonProceduresSubject : Subject where
  title := "NAS: common procedures, answers, failures and collisions"
  members := [⟨initiatesCommon.watch⟩, ⟨startsGuardTimer.watch⟩, ⟨stopsGuardTimer.watch⟩, ⟨abortsAtFailure.watch⟩, ⟨retransmitsAfterHandover.watch⟩, ⟨recoversLostAnswer.watch⟩,
    ⟨mayRerunTrigger.watch⟩, ⟨abandonsCommon.watch⟩, ⟨progressesBoth.watch⟩, ⟨doesNotAbandonCommon.watch⟩, ⟨proceedsWithInitial.watch⟩, ⟨leavesSameRequest.watch⟩,
    ⟨mayAuthenticateAgain.watch⟩]
  scenario := commonProceduresScenario
  together := Or.inr (by decide +kernel)

/-- T3560, T3570 and T3575 expire five times. -/
def commonExpiryScenario : List Event :=
  story 1000 "AMF1" (know [isNetwork]
    ++ on (isToInitiate securityModeControl) [sends .gpp (securityCommand 0x11 1), starts t3560]
    ++ on (expires t3560) [sends .gpp (securityCommand 0x11 1), starts t3560] [aborts securityModeControl]
    ++ on (expires t3560) [sends .gpp (securityCommand 0x11 1), starts t3560] [aborts securityModeControl]
    ++ on (expires t3560) [sends .gpp (securityCommand 0x11 1), starts t3560] [aborts securityModeControl]
    ++ on (expires t3560) [sends .gpp (securityCommand 0x11 1), starts t3560] [aborts securityModeControl]
    ++ on (expires t3560) [aborts securityModeControl] [starts t3560] ++ ends)
  ++ story 2000 "AMF2" (know [isNetwork]
    ++ on (isToInitiate identificationProcedure) [sends .gpp (identityRequest 1), starts t3570]
    ++ on (expires t3570) [sends .gpp (identityRequest 1), starts t3570] [aborts identificationProcedure]
    ++ on (expires t3570) [sends .gpp (identityRequest 1), starts t3570] [aborts identificationProcedure]
    ++ on (expires t3570) [sends .gpp (identityRequest 1), starts t3570] [aborts identificationProcedure]
    ++ on (expires t3570) [sends .gpp (identityRequest 1), starts t3570] [aborts identificationProcedure]
    ++ on (expires t3570) [aborts identificationProcedure, aborts anyProcedure] [starts t3570] ++ ends)
  ++ story 3000 "AMF3" (know [isNetwork]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]]
    ++ on ((expires t3575).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]] [(aborts nssaaProcedure).of [1]]
    ++ on ((expires t3575).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]] [(aborts nssaaProcedure).of [1]]
    ++ on ((expires t3575).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]] [(aborts nssaaProcedure).of [1]]
    ++ on ((expires t3575).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (starts t3575).of [1]] [(aborts nssaaProcedure).of [1]]
    ++ on ((expires t3575).of [1]) [(aborts nssaaProcedure).of [1], (completesAsFailure).of [1]] [(starts t3575).of [1]] ++ ends)

def commonExpirySubject : Subject where
  title := "NAS: common procedures, T3560, T3570 and T3575 expire"
  members := [⟨networkRepeats.watch⟩, ⟨networkDoesNotAbortYet.watch⟩, ⟨networkAbortsAtFifth.watch⟩, ⟨networkStopsRepeating.watch⟩]
  scenario := commonExpiryScenario
  together := Or.inr (by decide +kernel)

/-- A UE that is asked for its SUCI twice, for its IMEISV, for an identity that it does not have, and gets a 5GMM STATUS, as an AMF does. -/
def identificationScenario : List Event :=
  story 1000 "UE1" (know [isUe] ++ lack [identityUnavailable, runs t3519]
    ++ on (receives .gpp (identityRequest 1)) [performs freshSuci, sends .gpp (identityResponse suciExample), starts t3519, stores suciSent]
    ++ ends
    ++ on (receives .gpp (identityRequest 1)) [sends .gpp (identityResponse suciExample)]
    ++ ends
    ++ on (receives .gpp (identityRequest 5)) [sends .gpp (identityResponse imeisvExample)]
    ++ ends
    ++ on (receives .gpp (mmStatus 97)) [actsLocally] [actsOverRadio] ++ ends)
  ++ story 2000 "UE2" (know [isUe, identityUnavailable] ++ lack [hasUsim]
    ++ on (receives .gpp (identityRequest 5)) [sends .gpp (identityResponse noIdentity)]
    ++ ends
    ++ on (receives .gpp (identityRequest 1)) [sends .gpp (identityResponse noIdentity)] ++ ends)
  ++ story 5000 "AMF1" (know [isNetwork]
    ++ on (receives .gpp (mmStatus 97)) [actsLocally] [actsOverRadio] ++ ends)

def identificationSubject : Subject where
  title := "NAS: identification in the UE, and the 5GMM status"
  members := [⟨answersIdentityRequest.watch⟩, ⟨givesIdentity.watch⟩, ⟨saysNoIdentity.watch⟩, ⟨statusChangesNothing.watch⟩, ⟨statusMayActLocally.watch⟩]
  scenario := identificationScenario
  together := Or.inr (by decide +kernel)

/-- An AMF that authenticates a UE for an S-NSSAI, with success and without; UEs that answer, with each request of their own under way. -/
def sliceAuthenticationScenario : List Event :=
  story 1000 "AMF1" (know [isNetwork, registered .gpp]
    ++ on ((isGivenEap eapRequest).of [1]) [sends .gpp (nssaaCommand [1] (eapMessage 1)), (setsInfiniteTimer).of [1], (starts t3575).of [1]]
    ++ on (receives .gpp (nssaaComplete [1] (eapMessage 2))) [(stops t3575).of [1], (providesToServer).of [1]]
    ++ [(.fact, (sliceAuthenticated).of [1])]
    ++ on ((isGivenEap eapSuccess).of [1]) [sends .gpp (nssaaResult [1] (eapMessage 3)), (retains nssaaOutcome).of [1]] [(deletes nssaaOutcome).of [1]] ++ ends)
  ++ story 2000 "AMF2" (know [isNetwork, registered .gpp]
    ++ lack [(sliceAuthenticated).of [1]]
    ++ on ((isGivenEap eapFailure).of [1]) [sends .gpp (nssaaResult [1] (eapMessage 4)), (retains nssaaOutcome).of [1]] ++ ends)
  ++ story 3000 "AMF3" (know [isNetwork] ++ lack [supportsNssaa]
    ++ on ((isGivenEap eapRequest).of [1]) [] ++ ends)
  ++ story 4000 "AMF4" (know [isNetwork] ++ lack [homeSlice]
    ++ on ((isGivenEap eapRequest).of [1]) [] ++ ends)
  ++ story 10000 "UE1" (know [isUe]
    ++ [(.deed, starts t3346)]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) [stops t3346, (tellsUpper eapAndSlice).of [1]] [actsBeside]
    ++ on ((isGivenEap eapResponse).of [1]) [sends .gpp (nssaaComplete [1] (eapMessage 2))]
    ++ ends
    ++ on (receives .gpp (nssaaResult [1] (eapMessage 3))) [(tellsUpper eapAndSlice).of [1]] [actsBeside] ++ ends)
  ++ story 20000 "UE2" (know [isUe]
    ++ [(.deed, sends .gpp (ueRequest false [.gpp] 0 gutiExample))]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) [ignores theMessage, continues ueDeregistration] ++ ends)
  ++ story 30000 "UE3" (know [isUe]
    ++ [(.deed, sends .gpp (serviceRequest 0 (tlv 0x29 [1])))]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) [ignores theMessage, continues serviceProcedure] ++ ends)
  ++ story 40000 "UE4" (know [isUe]
    ++ [(.deed, sends .gpp (registrationRequest 2 suciExample (tlv 0x3c [8, 0, 1, 0])))]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) [ignores theMessage, continues registrationProcedure] ++ ends)
  ++ story 50000 "UE5" (know [isUe]
    ++ [(.deed, sends .gpp (ueRequest false [.non] 0 gutiExample))]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) [continues commonProcedure, continues ueDeregistration, (tellsUpper eapAndSlice).of [1]] [ignores theMessage] ++ ends)
  ++ story 60000 "UE6" (know [isUe]
    ++ [(.deed, sends .gpp (serviceRequest 0))]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) [continues commonProcedure, continues serviceProcedure, (tellsUpper eapAndSlice).of [1]] [ignores theMessage] ++ ends)
  ++ story 70000 "UE7" (know [isUe]
    ++ [(.deed, sends .gpp (registrationRequest 2 suciExample))]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) [continues commonProcedure, continues registrationProcedure, (tellsUpper eapAndSlice).of [1]] [ignores theMessage] ++ ends)
  ++ story 80000 "UE8" (know [isUe]
    ++ [(.deed, sends .gpp (registrationRequest 2 suciExample (tlv 0x3c [24, 0, 1, 0, 0, 1, 0])))]
    ++ on (receives .gpp (nssaaCommand [1] (eapMessage 1))) [continues commonProcedure, continues registrationProcedure, (tellsUpper eapAndSlice).of [1]] [ignores theMessage] ++ ends)
  ++ story 90000 "UE9" (know [isUe]
    ++ [(.deed, sends .gpp (ueRequest false [.non] 0 gutiExample))]
    ++ on (receives .non (nssaaCommand [1] (eapMessage 1))) [ignores theMessage, continues ueDeregistration] ++ ends)
  ++ story 100000 "UE10" (know [isUe]
    ++ [(.deed, sends .gpp (ueRequest false [.gpp] 0 gutiExample))]
    ++ on (receives .non (nssaaCommand [1] (eapMessage 1))) [continues commonProcedure, continues ueDeregistration, (tellsUpper eapAndSlice).of [1]] [ignores theMessage] ++ ends)

def sliceAuthenticationSubject : Subject where
  title := "NAS: network slice-specific authentication and authorization"
  members := [⟨relaysEap.watch⟩, ⟨relaysEapResponse.watch⟩, ⟨fillsNssaaMessage.watch⟩, ⟨fillsNssaaComplete.watch⟩, ⟨mayAuthenticateSlice.watch⟩, ⟨authenticatesNoOther.watch⟩,
    ⟨setsAuthenticatorTimer.watch⟩, ⟨retainsOutcome.watch⟩, ⟨keepsOutcome.watch⟩, ⟨passesEapUp.watch⟩, ⟨passesResponseOn.watch⟩, ⟨nssaaIsTransparent.watch⟩, ⟨ignoresNssaaCommand.watch⟩,
    ⟨proceedsWithNssaa.watch⟩, ⟨doesNotIgnoreNssaa.watch⟩, ⟨stopsT3346WhenReached.watch⟩]
  scenario := sliceAuthenticationScenario
  together := Or.inr (by decide +kernel)

/-- Each message of these procedures, and two protected ones, one of them with a Test Mode Control message. -/
def commonMessagesScenario : List Event :=
  story 1000 "UE1" ((.fact, isUe) :: [securityComplete (tlvE 0x77 imeisvExample), securityReject 24, identityResponse suciExample, mmStatus 97, nssaaComplete [1] (eapMessage 2), [0x7e, 0x02, 1, 2, 3, 4, 0] ++ securityComplete,
      authenticationResponse (tlv 0x2d (List.replicate 16 7)), authenticationResponse (tlvE 0x78 (eapMessage 2)), authenticationFailure 21 (tlv 0x30 (List.replicate 14 9))].map fun m => (.deed, sends .gpp m))
  ++ story 2000 "AMF1" ((.fact, isNetwork) :: [identityRequest 1, securityCommand 0x11 1 ([0xe1] ++ [0x57, 0x11] ++ tlv 0x36 [2] ++ tlvE 0x78 (eapMessage 3) ++ tlv 0x38 [0, 0] ++ tlv 0x19 [0xe0, 0xe0] ++ tlv 0x55 (List.replicate 64 1)), mmStatus 97, nssaaCommand [1] (eapMessage 1), nssaaResult [1, 1, 2, 3] (eapMessage 3), [0x7e, 0x02, 1, 2, 3, 4, 0, 0x0f, 0],
      authenticationRequest 1 (0x21 :: List.replicate 16 5 ++ tlv 0x20 (List.replicate 16 6)), authenticationRequest 1 (tlvE 0x78 (eapMessage 1)), authenticationResult 1 (eapMessage 3) (tlv 0x38 [0, 0] ++ tlv 0x55 (List.replicate 64 1)), authenticationReject (tlvE 0x78 (eapMessage 4))].map fun m => (.deed, sends .gpp m))

def commonMessagesSubject : Subject where
  title := "NAS: the messages of the common procedures"
  members := [⟨commonDirections.watch⟩, ⟨commonMandatory.watch⟩, ⟨commonOptional.watch⟩, ⟨protectedLayout.watch⟩]
  scenario := commonMessagesScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
