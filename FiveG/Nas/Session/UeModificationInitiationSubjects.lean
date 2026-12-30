import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Story

/-! The subjects of the UE-requested PDU session modification: when the UE starts it, what its PDU SESSION MODIFICATION REQUEST carries, what the SMF does with an MA PDU session modification and a port management information container (24.501 6.4.2.1 to 6.4.2.3). -/
namespace FiveG.Nas

def umi1Scenario : List Event :=
  story 1000 "Umiar0x0" (know [isUe, blockedBy t3396] ++ on revokesRqos [initiates ueReleaseProc] ++ ends)
  ++   story 1100 "Umiar0x1" (know [isUe, blockedBy t3584] ++ on revokesRqos [initiates ueReleaseProc] ++ ends)
  ++   story 2000 "Umiar1x0" (know [isUe, blockedBy t3396] ++ on revokesRqos [] [initiates ueModificationProc] ++ ends)
  ++   story 2100 "Umiar1x1" (know [isUe, blockedBy t3584] ++ on revokesRqos [] [initiates ueModificationProc] ++ ends)
  ++   story 3000 "Umiar2x0" (know [isUe, expiredTimer t3396, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, needsCapabilityIndication] ++ lack [modificationDone] ++ on backOffEnds [initiates ueModificationProc] ++ ends)
  ++   story 3100 "Umiar2x1" (know [isUe, expiredTimer t3584, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, needsCapabilityIndication] ++ lack [modificationDone] ++ on backOffEnds [initiates ueModificationProc] ++ ends)
  ++   story 4000 "Umiar3x0" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, needsCapabilityIndication, heldInNonAllowedService] ++ lack [modificationDone] ++ on normalServiceEntered [initiates ueModificationProc] ++ ends)
  ++   story 5000 "Umiar4x0" (know [isUe, emergencySession] ++ lack [forCapabilityIndication, forErrorCase] ++ on wantsSm [] [initiates ueModificationProc] ++ ends)

def umi1Subject : Subject where
  title := "5GSM: the UE-requested modification, part 1"
  members := [⟨releasesInsteadOfRevoking.watch⟩, ⟨noRevokingModificationWhileHeld.watch⟩, ⟨capabilitiesAfterBackOff.watch⟩, ⟨capabilitiesAfterNormalService.watch⟩, ⟨noModificationForEmergency.watch⟩]
  scenario := umi1Scenario
  together := Or.inr (by decide +kernel)

def umi2Scenario : List Event :=
  story 1000 "Umibr0x0" (know [isUe] ++ on (initiates ueModificationProc) [smDeed "PDU SESSION MODIFICATION REQUEST created", smDeed "PTI value not in use allocated", modRequestHas "PTI" "the PTI allocated"] ++ ends)
  ++   story 2000 "Umibr1x0" (know [isUe] ++ lack [dataOffChange] ++ on (initiates ueModificationProc) [transportsSm modificationRequestName, smDeed "PDU session ID transported with the request", ulRequestTypeIs "modification request", starts t3581] ++ ends)
  ++   story 2100 "Umibr1x1" (know [isUe, dataOffChange] ++ on (initiates ueModificationProc) [transportsSm modificationRequestName, smDeed "PDU session ID transported with the request", starts t3581] ++ ends)
  ++   story 3000 "Umibr2x0" (know [isUe, dataOffChange] ++ on (initiates ueModificationProc) [] [ulRequestTypeIs "modification request"] ++ ends)
  ++   story 4000 "Umibr3x0" (know [isUe, requestsSpecificQos] ++ lack [buildsEstablishment, controlPlaneOnly] ++ on buildsSmRequest [modRequestHas "Requested QoS rules or Requested QoS flow descriptions" "requested QoS rules, requested QoS flow descriptions or both"] ++ ends)
  ++   story 5000 "Umibr4x0" (know [isUe] ++ lack [buildsEstablishment] ++ on buildsSmRequest [] [modRequestHas "Requested QoS rules" "modification or deletion of a packet filter not created by the UE"] ++ ends)

def umi2Subject : Subject where
  title := "5GSM: the UE-requested modification, part 2"
  members := [⟨createsModificationRequest.watch⟩, ⟨transportsModificationRequest.watch⟩, ⟨noRequestTypeForDataOff.watch⟩, ⟨requestsQosHandling.watch⟩, ⟨onlyOwnFilters.watch⟩]
  scenario := umi2Scenario
  together := Or.inr (by decide +kernel)

def umi3Scenario : List Event :=
  story 1000 "Umicr0x0" (know [isUe, wantsDedicatedFlow] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Requested QoS rules" "rule operation code: Create new QoS rule", modRequestHas "Requested QoS rules" "segregation bit: Segregation requested"] ++ ends)
  ++   story 2000 "Umicr1x0" (know [isUe, requestsSpecificQos, newRulesAsked] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Requested QoS rules" "QRI: no QoS rule identifier assigned"] ++ ends)
  ++   story 2100 "Umicr1x1" (know [isUe, requestsSpecificQos] ++ lack [buildsEstablishment, newRulesAsked] ++ on buildsSmRequest [modRequestHas "Requested QoS rules" "QRI: those of the existing QoS rules concerned"] ++ ends)
  ++   story 3000 "Umicr2x0" (know [isUe, requestsSpecificQos, newDescriptionsAsked] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Requested QoS flow descriptions" "QFI: no QoS flow identifier assigned"] ++ ends)
  ++   story 3100 "Umicr2x1" (know [isUe, requestsSpecificQos] ++ lack [buildsEstablishment, newDescriptionsAsked] ++ on buildsSmRequest [modRequestHas "Requested QoS flow descriptions" "QFI: those of the existing QoS flow descriptions concerned"] ++ ends)
  ++   story 4000 "Umicr3x0" (know [isUe, mbsJoinOp] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Requested MBS container" "MBS operation: Join multicast MBS session", modRequestHas "Requested MBS container" "multicast MBS session information"] ++ ends)
  ++   story 4100 "Umicr3x1" (know [isUe, mbsLeaveOp] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Requested MBS container" "MBS operation: Leave MBS session", modRequestHas "Requested MBS container" "multicast MBS session information"] ++ ends)
  ++   story 5000 "Umicr4x0" (know [isUe, localMbs, validMbsArea] ++ lack [taiInMbsArea, cellInMbsArea] ++ on wantsMbsJoin [] [joinsMbs] ++ ends)

def umi3Subject : Subject where
  title := "5GSM: the UE-requested modification, part 3"
  members := [⟨asksSegregation.watch⟩, ⟨qriOfRequest.watch⟩, ⟨qfiOfRequest.watch⟩, ⟨mbsContainerInRequest.watch⟩, ⟨noLocalJoinOutsideArea.watch⟩]
  scenario := umi3Scenario
  together := Or.inr (by decide +kernel)

def umi4Scenario : List Event :=
  story 1000 "Umidr0x0" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, ipOrEthernet, givesRqosSupport] ++ lack [buildsEstablishment, controlPlaneOnly, indicatedBefore "RQoS", rqosRevoked] ++ on buildsSmRequest [modRequestHas "5GSM capability" "RQoS bit: Reflective QoS supported"] ++ ends)
  ++   story 1100 "Umidr0x1" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, ipOrEthernet, givesRqosNoSupport] ++ lack [buildsEstablishment, controlPlaneOnly, indicatedBefore "RQoS"] ++ on buildsSmRequest [modRequestHas "5GSM capability" "RQoS bit: Reflective QoS not supported"] ++ ends)
  ++   story 2000 "Umidr1x0" (know [isUe, revokingRqos] ++ lack [buildsEstablishment, controlPlaneOnly] ++ on buildsSmRequest [modRequestHas "5GSM capability" "RQoS bit: Reflective QoS not supported"] ++ ends)
  ++   story 3000 "Umidr2x0" (know [isUe, rqosRevoked] ++ lack [buildsEstablishment] ++ on buildsSmRequest [] [modRequestHas "5GSM capability" "RQoS bit: Reflective QoS supported"] ++ ends)
  ++   story 4000 "Umidr3x0" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, sessionType "IPv6", givesMh6Support] ++ lack [buildsEstablishment, controlPlaneOnly, indicatedBefore "MH6-PDU"] ++ on buildsSmRequest [modRequestHas "5GSM capability" "MH6-PDU bit: Multi-homed IPv6 PDU session supported"] ++ ends)
  ++   story 4100 "Umidr3x1" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, sessionType "IPv6", givesMh6NoSupport] ++ lack [buildsEstablishment, controlPlaneOnly, indicatedBefore "MH6-PDU"] ++ on buildsSmRequest [modRequestHas "5GSM capability" "MH6-PDU bit: Multi-homed IPv6 PDU session not supported"] ++ ends)
  ++   story 5000 "Umidr4x0" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, ipOrEthernet, moreThan16Filters] ++ lack [buildsEstablishment, controlPlaneOnly, indicatedBefore "packet filters"] ++ on buildsSmRequest [modRequestHas "Maximum number of supported packet filters" "the number supported for the PDU session"] ++ ends)

def umi4Subject : Subject where
  title := "5GSM: the UE-requested modification, part 4"
  members := [⟨rqosBitAfterS1.watch⟩, ⟨rqosBitAtRevocation.watch⟩, ⟨neverRqosAgain.watch⟩, ⟨mh6BitAfterS1.watch⟩, ⟨filterNumberAfterS1.watch⟩]
  scenario := umi4Scenario
  together := Or.inr (by decide +kernel)

def umi5Scenario : List Event :=
  story 1000 "Umier0x0" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26] ++ lack [buildsEstablishment, controlPlaneOnly, indicatedBefore "integrity rate"] ++ on buildsSmRequest [modRequestHas "Integrity protection maximum data rate" ""] ++ ends)
  ++   story 2000 "Umier1x0" (know [isUe, deletesForErrors] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas smCauseIe "a 5GSM cause"] ++ ends)
  ++   story 3000 "Umier2x0" (know [isUe, dataOffChange] ++ lack [buildsEstablishment] ++ on buildsSmRequest [givesDataOffStatus] ++ ends)
  ++   story 4000 "Umier3x0" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, wantsAlwaysOn] ++ lack [buildsEstablishment, controlPlaneOnly, indicatedBefore "always-on"] ++ on buildsSmRequest [modRequestHas "Always-on PDU session requested" "Always-on PDU session requested"] ++ ends)
  ++   story 5000 "Umier4x0" (know [isUe, supportsPortTransfer] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "5GSM capability" "TPMIC bit: transfer of port management information containers supported"] ++ ends)

def umi5Subject : Subject where
  title := "5GSM: the UE-requested modification, part 5"
  members := [⟨integrityRateAfterS1.watch⟩, ⟨causeWhenDeletingForErrors.watch⟩, ⟨dataOffStatusInModification.watch⟩, ⟨alwaysOnAfterS1.watch⟩, ⟨mayIndicatePortTransfer.watch⟩]
  scenario := umi5Scenario
  together := Or.inr (by decide +kernel)

def umi6Scenario : List Event :=
  story 1000 "Umifr0x0" (know [isUe] ++ lack [buildsEstablishment, supportsPortTransfer] ++ on buildsSmRequest [] [modRequestHas "5GSM capability" "TPMIC bit: transfer of port management information containers supported"] ++ ends)
  ++   story 2000 "Umifr1x0" (know [isUe, portInfoToDeliver] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Port management information container" ""] ++ ends)
  ++   story 3000 "Umifr2x0" (know [isUe, renegotiatesIpCompression, networkOffersIpCompression] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "IP header compression configuration" ""] ++ ends)
  ++   story 3100 "Umifr2x1" (know [isUe, renegotiatesEthernetCompression, networkOffersEthernetCompression] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Ethernet header compression configuration" ""] ++ ends)
  ++   story 4000 "Umifr3x0" (know [isUe, renegotiatesIpCompression] ++ lack [buildsEstablishment, networkOffersIpCompression] ++ on buildsSmRequest [] [modRequestHas "IP header compression configuration" ""] ++ ends)
  ++   story 4100 "Umifr3x1" (know [isUe, renegotiatesEthernetCompression] ++ lack [buildsEstablishment, networkOffersEthernetCompression] ++ on buildsSmRequest [] [modRequestHas "Ethernet header compression configuration" ""] ++ ends)
  ++   story 5000 "Umifr4x0" (know [isUe, singleRegistration, networkSupportsN26, sessionType "IPv4", ueOffersIpCompression, networkOffersIpCompression] ++ on changedToN1 [initiates ueModificationProc, modRequestHas "IP header compression configuration" ""] ++ ends)
  ++   story 5100 "Umifr4x1" (know [isUe, singleRegistration, networkSupportsN26, sessionType "IPv6", ueOffersIpCompression, networkOffersIpCompression] ++ on changedToN1 [initiates ueModificationProc, modRequestHas "IP header compression configuration" ""] ++ ends)

def umi6Subject : Subject where
  title := "5GSM: the UE-requested modification, part 6"
  members := [⟨noPortTransferBitWithoutSupport.watch⟩, ⟨portContainerInModification.watch⟩, ⟨compressionRenegotiation.watch⟩, ⟨noRenegotiationWithoutOffer.watch⟩, ⟨negotiatesCompressionAfterS1.watch⟩]
  scenario := umi6Scenario
  together := Or.inr (by decide +kernel)

def umi7Scenario : List Event :=
  story 1000 "Umigr0x0" (know [isUe, modifiesForC2] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Service-level-AA container" "service-level device ID: the CAA-level UAV ID"] ++ ends)
  ++   story 1100 "Umigr0x1" (know [isUe, modifiesForC2, c2PayloadAvailable] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Service-level-AA container" "service-level-AA payload: the C2 authorization payload", modRequestHas "Service-level-AA container" "service-level-AA payload type: C2 authorization payload"] ++ ends)
  ++   story 2000 "Umigr1x0" (know [isUe, modifiesPinSession] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Non-3GPP delay budget" ""] ++ ends)
  ++   story 3000 "Umigr2x0" (know [isUe] ++ lack [buildsEstablishment, modifiesPinSession] ++ on buildsSmRequest [] [modRequestHas "Non-3GPP delay budget" ""] ++ ends)
  ++   story 4000 "Umigr3x0" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, supportsDnsInPco, sessionType "IPv4"] ++ lack [buildsEstablishment, indicatedBefore "DNS"] ++ on buildsSmRequest [modRequestHas epcoIe "DNS server IPv4 address request"] ++ ends)
  ++   story 4100 "Umigr3x1" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, supportsDnsInPco, sessionType "IPv4v6"] ++ lack [buildsEstablishment, indicatedBefore "DNS"] ++ on buildsSmRequest [modRequestHas epcoIe "DNS server IPv4 address request", modRequestHas epcoIe "DNS server IPv6 address request"] ++ ends)
  ++   story 5000 "Umigr4x0" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, supportsEasRediscovery] ++ lack [buildsEstablishment, indicatedBefore "EAS rediscovery"] ++ on buildsSmRequest [modRequestHas epcoIe "EAS rediscovery support indication"] ++ ends)

def umi7Subject : Subject where
  title := "5GSM: the UE-requested modification, part 7"
  members := [⟨c2ContainerInModification.watch⟩, ⟨mayGiveDelayBudget.watch⟩, ⟨noDelayBudgetOtherwise.watch⟩, ⟨dnsRequestAfterS1.watch⟩, ⟨rediscoveryAfterS1.watch⟩]
  scenario := umi7Scenario
  together := Or.inr (by decide +kernel)

def umi8Scenario : List Event :=
  story 1000 "Umihr0x0" (know [isUe, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, supportsEdc] ++ lack [buildsEstablishment, indicatedBefore "EDC"] ++ on buildsSmRequest [modRequestHas epcoIe "EDC support indicator"] ++ ends)
  ++   story 2000 "Umihr1x0" (know [isUe, reportsUrsp] ++ lack [buildsEstablishment, establishedInS1] ++ on buildsSmRequest [modRequestHas "URSP rule enforcement reports" ""] ++ ends)
  ++   story 2100 "Umihr1x1" (know [isUe, reportsUrsp, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, enforcedInS1] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "URSP rule enforcement reports" ""] ++ ends)
  ++   story 3000 "Umihr2x0" (know [isUe, supportsRtpmmii] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "5GSM capability" "RTPMMII bit: (S)RTP multiplexed media identification information supported"] ++ ends)
  ++   story 4000 "Umihr3x0" (know [isUe] ++ lack [buildsEstablishment, supportsRtpmmii] ++ on buildsSmRequest [] [modRequestHas "5GSM capability" "RTPMMII bit: (S)RTP multiplexed media identification information supported"] ++ ends)
  ++   story 5000 "Umihr4x0" (know [isUe, establishedInS1, afterChangeToN1, atsssNetwork] ++ lack [buildsEstablishment, controlPlaneOnly] ++ on buildsSmRequest [smDeed "modification of the PDU session to an MA PDU session asked", maInfoIs "MA PDU session network upgrade is allowed"] ++ ends)

def umi8Subject : Subject where
  title := "5GSM: the UE-requested modification, part 8"
  members := [⟨edcAfterS1.watch⟩, ⟨urspReportsInModification.watch⟩, ⟨mayIndicateRtpmmii.watch⟩, ⟨noRtpmmiiWithoutSupport.watch⟩, ⟨mayAskMaUpgrade.watch⟩]
  scenario := umi8Scenario
  together := Or.inr (by decide +kernel)

def umi9Scenario : List Event :=
  story 1000 "Umiir0x0" (know [isUe, allowsMaUpgrade] ++ lack [buildsEstablishment] ++ on buildsSmRequest [maInfoIs "MA PDU session network upgrade is allowed", ulRequestTypeIs "modification request"] ++ ends)
  ++   story 2000 "Umiir1x0" (know [isUe, asksMaUpgrade] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "5GSM capability" "ATSSS-ST bits: the ATSSS-LL and MPTCP functionalities supported", modRequestHas "5GSM capability" "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits: the functionalities supported"] ++ ends)
  ++   story 2100 "Umiir1x1" (know [isUe, allowsMaUpgrade] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "5GSM capability" "ATSSS-ST bits: the ATSSS-LL and MPTCP functionalities supported", modRequestHas "5GSM capability" "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits: the functionalities supported"] ++ ends)
  ++   story 3000 "Umiir2x0" (know [isUe, measuresPerFlow] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "5GSM capability" "APMQF bit: access performance measurements per QoS flow supported"] ++ ends)
  ++   story 4000 "Umiir3x0" (know [isUe, modifiesForDeviceQos] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Non-3GPP device information" ""] ++ ends)
  ++   story 4100 "Umiir3x1" (know [isUe, suspendsDeviceQos] ++ lack [buildsEstablishment] ++ on buildsSmRequest [modRequestHas "Non-3GPP device information" "entries of the device identifiers without connection information field"] ++ ends)
  ++   story 5000 "Umiir4x0" (know [isUe, modifiesForDeviceQos] ++ lack [buildsEstablishment] ++ on buildsSmRequest [] [smDeed "parameters other than the Non-3GPP device information IE in the request"] ++ ends)

def umi9Subject : Subject where
  title := "5GSM: the UE-requested modification, part 9"
  members := [⟨allowsUpgradeWithRequestType.watch⟩, ⟨atsssBitsForMa.watch⟩, ⟨apmqfBit.watch⟩, ⟨deviceInfoInModification.watch⟩, ⟨deviceInfoAlone.watch⟩]
  scenario := umi9Scenario
  together := Or.inr (by decide +kernel)

def umi10Scenario : List Event :=
  story 1000 "Umijr0x0" (know [isNetwork, smMessageIs modificationRequestName, forMaModification, newSteeringBits] ++ lack [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [readsSteeringFrom "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits"] ++ ends)
  ++   story 1100 "Umijr0x1" (know [isNetwork, smMessageIs modificationRequestName, forMaModification] ++ lack [newSteeringBits, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [readsSteeringFrom "ATSSS-ST bits"] ++ ends)
  ++   story 2000 "Umijr1x0" (know [isNetwork, smMessageIs modificationRequestName, forMaModification, requestIndicates "other steering functionalities with ATSSS-LL in active-standby mode only", dnnAllows "the steering functionalities indicated and ATSSS-LL in any of its modes"] ++ lack [dnnAllows "RTT measurement without PMF", sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [ensuresCapability "DL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby, load balancing or priority based mode; UL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby mode"] ++ ends)
  ++   story 2100 "Umijr1x1" (know [isNetwork, smMessageIs modificationRequestName, forMaModification, requestIndicates "other steering functionalities with ATSSS-LL in active-standby mode only", dnnAllows "the steering functionalities indicated and ATSSS-LL in any of its modes", dnnAllows "RTT measurement without PMF"] ++ lack [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [ensuresCapability "DL: those indicated but MPQUIC-E, and ATSSS-LL in any of its modes; UL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby mode"] ++ ends)
  ++   story 3000 "Umijr2x0" (know [isNetwork, smMessageIs modificationRequestName, withIe "Port management information container"] ++ lack [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [smDeed "port management information container handled as 23.501 and 23.502 say"] ++ ends)

def umi10Subject : Subject where
  title := "5GSM: the UE-requested modification, part 10"
  members := [⟨readsSteeringBits.watch⟩, ⟨ensuresSteeringCapability.watch⟩, ⟨handlesPortContainer.watch⟩]
  scenario := umi10Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
