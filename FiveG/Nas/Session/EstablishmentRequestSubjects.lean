import FiveG.Nas.Session.EstablishmentRequest
import FiveG.Nas.Story

/-! The subjects of EstablishmentRequest.lean: 5GSM: what the UE puts in the PDU SESSION ESTABLISHMENT REQUEST (24.501 6.4.1.2). -/
namespace FiveG.Nas

def establishmentRequest1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isUe, buildsEstablishment, newSession] ++ lack [] ++ on buildsSmRequest [allocatesUnusedId] ++ ends)
  ++ story 1100 "Est1r1x0" (know [isUe, buildsEstablishment, newSession, n5cwDevice, requestOver3gpp] ++ lack [] ++ on buildsSmRequest [] [allocatesId15] ++ ends)
  ++ story 1200 "Est1r2x0" (know [isNetwork, buildsEstablishment, newSession, isTwifForN5cw] ++ lack [] ++ on buildsSmRequest [allocatesId15] ++ ends)
  ++ story 1300 "Est1r3x0" (know [isUe, buildsEstablishment] ++ lack [] ++ on buildsSmRequest [allocatesUnusedPti] ++ ends)
  ++ story 1400 "Est1r4x0" (know [isUe, buildsEstablishment, newEmergency] ++ lack [] ++ on buildsSmRequest [estSets sessionTypeField "the IP version capability of 6.2.4.2"] ++ ends)
  ++ story 1500 "Est1r5x0" (know [isUe, buildsEstablishment, newSession] ++ lack [newEmergency] ++ on buildsSmRequest [estSets sessionTypeField "IPv4, IPv6, IPv4v6, Ethernet or Unstructured by URSP or local configuration and the IP version capability"] ++ ends)
  ++ story 1600 "Est1r6x0" (know [isUe, buildsEstablishment, newSession, asksSscMode] ++ lack [newEmergency] ++ on buildsSmRequest [estSets "SSC mode" "the SSC mode requested"] ++ ends)
  ++ story 1700 "Est1r7x0" (know [isUe, buildsEstablishment, sessionType "Ethernet"] ++ lack [] ++ on buildsSmRequest [] [estSets "SSC mode" "SSC mode 3"] ++ ends)
  ++ story 1800 "Est1r7x1" (know [isUe, buildsEstablishment, sessionType "Unstructured"] ++ lack [] ++ on buildsSmRequest [] [estSets "SSC mode" "SSC mode 3"] ++ ends)
  ++ story 1900 "Est1r8x0" (know [isUe, buildsEstablishment, asksEpsTransfer] ++ lack [] ++ on buildsSmRequest [estSets "SSC mode" "SSC mode 1"] ++ ends)
  ++ story 2000 "Est1r8x1" (know [isUe, buildsEstablishment, asksUntrustedTransfer] ++ lack [] ++ on buildsSmRequest [estSets "SSC mode" "SSC mode 1"] ++ ends)
  ++ story 2100 "Est1r8x2" (know [isUe, buildsEstablishment, newEmergency] ++ lack [] ++ on buildsSmRequest [estSets "SSC mode" "SSC mode 1"] ++ ends)
  ++ story 2200 "Est1r9x0" (know [isUe, buildsEstablishment, newSession] ++ lack [newEmergency] ++ on buildsSmRequest [estIncludes "SM PDU DN request container IE with a DN-specific identity in NAI format"] ++ ends)
  ++ story 2300 "Est1r10x0" (know [isUe, buildsEstablishment, intendsMbsJoin, newSession] ++ lack [] ++ on buildsSmRequest [estIncludes "Requested MBS container IE"] ++ ends)
  ++ story 2400 "Est1r10x1" (know [isUe, buildsEstablishment, intendsMbsJoin, forTransferTo3gpp] ++ lack [] ++ on buildsSmRequest [estIncludes "Requested MBS container IE"] ++ ends)
  ++ story 2500 "Est1r10x2" (know [isUe, buildsEstablishment, intendsMbsJoin, asksEpsTransfer] ++ lack [] ++ on buildsSmRequest [estIncludes "Requested MBS container IE"] ++ ends)
  ++ story 2600 "Est1r10x3" (know [isUe, buildsEstablishment, intendsMbsJoin, asksUntrustedTransfer] ++ lack [] ++ on buildsSmRequest [estIncludes "Requested MBS container IE"] ++ ends)
  ++ story 2700 "Est1r10x4" (know [isUe, buildsEstablishment, intendsMbsJoin, forMaOtherAccess, requestOver3gpp] ++ lack [] ++ on buildsSmRequest [estIncludes "Requested MBS container IE"] ++ ends)

def establishmentRequest1Subject : Subject where
  title := "5GSM: what the UE puts in the PDU SESSION ESTABLISHMENT REQUEST, part 1"
  members := [⟨allocatesNewSessionId.watch⟩, ⟨n5cwAvoidsId15.watch⟩, ⟨twifAllocatesId15.watch⟩, ⟨allocatesPti.watch⟩, ⟨emergencyTypeFromCapability.watch⟩, ⟨typeFromPolicy.watch⟩, ⟨setsRequestedSscMode.watch⟩, ⟨noSscMode3ForNonIp.watch⟩, ⟨sscMode1ForTransfersAndEmergency.watch⟩, ⟨mayGiveDnIdentity.watch⟩, ⟨shouldAskMbsJoin.watch⟩]
  scenario := establishmentRequest1Scenario
  together := Or.inr (by decide +kernel)

def establishmentRequest2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isUe, buildsEstablishment, mbsContainerPut] ++ lack [] ++ on buildsSmRequest [estSets "MBS operation" "Join multicast MBS session", estIncludes "multicast MBS session information"] ++ ends)
  ++ story 1100 "Est2r0x1" (know [isUe, buildsEstablishment, mbsContainerPut, tmgiAvailable] ++ lack [] ++ on buildsSmRequest [estSets "Type of multicast MBS session ID" "Temporary Mobile Group Identity (TMGI)", estSets "multicast MBS session ID" "the TMGI"] ++ ends)
  ++ story 1200 "Est2r0x2" (know [isUe, buildsEstablishment, mbsContainerPut, sourceIpAvailable] ++ lack [] ++ on buildsSmRequest [estSets "Type of multicast MBS session ID" "Source specific IP multicast address", estSets "Source and Destination IP address information" "the corresponding values"] ++ ends)
  ++ story 1300 "Est2r1x0" (know [isUe, buildsEstablishment, localMbsOutside] ++ lack [] ++ on buildsSmRequest [] [estIncludes "join of the multicast MBS session for local MBS service"] ++ ends)
  ++ story 1400 "Est2r2x0" (know [isUe, buildsEstablishment, newSession, sessionType "IPv4", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 1500 "Est2r2x1" (know [isUe, buildsEstablishment, newSession, sessionType "IPv6", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 1600 "Est2r2x2" (know [isUe, buildsEstablishment, newSession, sessionType "IPv4v6", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 1700 "Est2r2x3" (know [isUe, buildsEstablishment, newSession, sessionType "Ethernet", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 1800 "Est2r2x4" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "IPv4", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 1900 "Est2r2x5" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "IPv6", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 2000 "Est2r2x6" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "IPv4v6", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 2100 "Est2r2x7" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "Ethernet", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 2200 "Est2r2x8" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "non-IP", localInfo "Ethernet", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 2300 "Est2r2x9" (know [isUe, buildsEstablishment, asksUntrustedTransfer, pdnType "IPv4", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 2400 "Est2r2x10" (know [isUe, buildsEstablishment, asksUntrustedTransfer, pdnType "IPv6", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)
  ++ story 2500 "Est2r2x11" (know [isUe, buildsEstablishment, asksUntrustedTransfer, pdnType "IPv4v6", supportsRqos] ++ lack [] ++ on buildsSmRequest [estCapability "RQoS" "Reflective QoS supported"] ++ ends)

def establishmentRequest2Subject : Subject where
  title := "5GSM: what the UE puts in the PDU SESSION ESTABLISHMENT REQUEST, part 2"
  members := [⟨fillsMbsJoin.watch⟩, ⟨noLocalMbsJoinOutside.watch⟩, ⟨shouldIndicateRqos.watch⟩]
  scenario := establishmentRequest2Scenario
  together := Or.inr (by decide +kernel)

def establishmentRequest3Scenario : List Event :=
  story 1000 "Est3r0x0" (know [isUe, buildsEstablishment, newSession, sessionType "IPv4", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 1100 "Est3r0x1" (know [isUe, buildsEstablishment, newSession, sessionType "IPv6", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 1200 "Est3r0x2" (know [isUe, buildsEstablishment, newSession, sessionType "IPv4v6", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 1300 "Est3r0x3" (know [isUe, buildsEstablishment, newSession, sessionType "Ethernet", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 1400 "Est3r0x4" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "IPv4", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 1500 "Est3r0x5" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "IPv6", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 1600 "Est3r0x6" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "IPv4v6", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 1700 "Est3r0x7" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "Ethernet", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 1800 "Est3r0x8" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnType "non-IP", localInfo "Ethernet", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 1900 "Est3r0x9" (know [isUe, buildsEstablishment, asksUntrustedTransfer, pdnType "IPv4", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 2000 "Est3r0x10" (know [isUe, buildsEstablishment, asksUntrustedTransfer, pdnType "IPv6", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 2100 "Est3r0x11" (know [isUe, buildsEstablishment, asksUntrustedTransfer, pdnType "IPv4v6", moreThan16Filters] ++ lack [] ++ on buildsSmRequest [estIncludes "Maximum number of supported packet filters IE"] ++ ends)
  ++ story 2200 "Est3r1x0" (know [isUe, buildsEstablishment, supportsE8, newSession, sessionType "Ethernet"] ++ lack [] ++ on buildsSmRequest [estCapability "E8PCPDEI" "supported"] ++ ends)
  ++ story 2300 "Est3r1x1" (know [isUe, buildsEstablishment, supportsE8, asksEpsTransfer, pdnType "Ethernet"] ++ lack [] ++ on buildsSmRequest [estCapability "E8PCPDEI" "supported"] ++ ends)
  ++ story 2400 "Est3r1x2" (know [isUe, buildsEstablishment, supportsE8, asksEpsTransfer, pdnType "non-IP", localInfo "Ethernet"] ++ lack [] ++ on buildsSmRequest [estCapability "E8PCPDEI" "supported"] ++ ends)
  ++ story 2500 "Est3r2x0" (know [isUe, buildsEstablishment] ++ lack [] ++ on buildsSmRequest [estIncludes "Integrity protection maximum data rate IE"] ++ ends)
  ++ story 2600 "Est3r3x0" (know [isUe, buildsEstablishment, ueEthernetS1, sessionType "Ethernet"] ++ lack [] ++ on buildsSmRequest [estCapability "EPT-S1" "Ethernet PDN type in S1 mode supported"] ++ ends)
  ++ story 2700 "Est3r4x0" (know [isUe, buildsEstablishment, newSession, wantsAlwaysOnSession] ++ lack [] ++ on buildsSmRequest [estIncludes "Always-on PDU session requested IE set to Always-on PDU session requested"] ++ ends)

def establishmentRequest3Subject : Subject where
  title := "5GSM: what the UE puts in the PDU SESSION ESTABLISHMENT REQUEST, part 3"
  members := [⟨givesFilterMaximum.watch⟩, ⟨indicatesE8.watch⟩, ⟨givesIntegrityRates.watch⟩, ⟨indicatesEthernetInS1.watch⟩, ⟨asksAlwaysOn.watch⟩]
  scenario := establishmentRequest3Scenario
  together := Or.inr (by decide +kernel)

def establishmentRequest4Scenario : List Event :=
  story 1000 "Est4r0x0" (know [isUe, buildsEstablishment, asksHandover] ++ lack [] ++ on buildsSmRequest [usesStoredId] ++ ends)
  ++ story 1100 "Est4r0x1" (know [isUe, buildsEstablishment, asksEpsTransfer] ++ lack [] ++ on buildsSmRequest [usesStoredId] ++ ends)
  ++ story 1200 "Est4r0x2" (know [isUe, buildsEstablishment, asksUntrustedTransfer] ++ lack [] ++ on buildsSmRequest [usesStoredId] ++ ends)
  ++ story 1300 "Est4r0x3" (know [isUe, buildsEstablishment, asksHandover] ++ lack [forEmergencySession] ++ on buildsSmRequest [usesStoredSlice] ++ ends)
  ++ story 1400 "Est4r0x4" (know [isUe, buildsEstablishment, asksEpsTransfer] ++ lack [forEmergencySession] ++ on buildsSmRequest [usesStoredSlice] ++ ends)
  ++ story 1500 "Est4r0x5" (know [isUe, buildsEstablishment, asksUntrustedTransfer] ++ lack [forEmergencySession] ++ on buildsSmRequest [usesStoredSlice] ++ ends)
  ++ story 1600 "Est4r1x0" (know [isUe, buildsEstablishment, n5cwDevice, forTransferTo3gpp] ++ lack [] ++ on buildsSmRequest [estSets "PDU session ID" "PDU session identity value 15"] ++ ends)
  ++ story 1700 "Est4r2x0" (know [isUe, buildsEstablishment, newSession, networkSupportsAtsss] ++ lack [] ++ on buildsSmRequest [estTransports "MA PDU session network upgrade is allowed, with the request type initial request"] ++ ends)
  ++ story 1800 "Est4r3x0" (know [isUe, buildsEstablishment, newSession] ++ lack [networkSupportsAtsss] ++ on buildsSmRequest [] [estTransports "MA PDU session network upgrade is allowed, with the request type initial request"] ++ ends)
  ++ story 1900 "Est4r4x0" (know [isUe, buildsEstablishment, newMa, onBothSamePlmn] ++ lack [sliceInBothAllowed] ++ on buildsSmRequest [] [estTransports sliceIe] ++ ends)
  ++ story 2000 "Est4r5x0" (know [isUe, buildsEstablishment, forMaOtherAccess] ++ lack [] ++ on buildsSmRequest [estRequestType maRequest, usesStoredId, usesStoredSlice] ++ ends)
  ++ story 2100 "Est4r6x0" (know [isUe, buildsEstablishment, newMa] ++ lack [] ++ on buildsSmRequest [estCapability "ATSSS-ST" "the ATSSS-LL and MPTCP functionalities supported", estCapability "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP, MPQUIC-E" "the functionalities supported"] ++ ends)
  ++ story 2200 "Est4r6x1" (know [isUe, buildsEstablishment, newSession, allowingUpgrade] ++ lack [] ++ on buildsSmRequest [estCapability "ATSSS-ST" "the ATSSS-LL and MPTCP functionalities supported", estCapability "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP, MPQUIC-E" "the functionalities supported"] ++ ends)
  ++ story 2300 "Est4r7x0" (know [isUe, buildsEstablishment, measuresPerFlow] ++ lack [] ++ on buildsSmRequest [estCapability "APMQF" "Access performance measurements per QoS flow supported"] ++ ends)
  ++ story 2400 "Est4r8x0" (know [isUe, buildsEstablishment, newMa, supportsPdnAsMaResource] ++ lack [] ++ on buildsSmRequest [estEpco "ATSSS request parameter"] ++ ends)
  ++ story 2500 "Est4r9x0" (know [isUe, buildsEstablishment, supportsRds] ++ lack [] ++ on buildsSmRequest [requestsRds] ++ ends)
  ++ story 2600 "Est4r10x0" (know [isUe, buildsEstablishment, supportsDnsTls] ++ lack [] ++ on buildsSmRequest [estEpco "DNS server security information indicator"] ++ ends)
  ++ story 2700 "Est4r11x0" (know [isUe, buildsEstablishment, supportsDnsTls] ++ lack [] ++ on buildsSmRequest [estEpco "DNS server security protocol support"] ++ ends)

def establishmentRequest4Subject : Subject where
  title := "5GSM: what the UE puts in the PDU SESSION ESTABLISHMENT REQUEST, part 4"
  members := [⟨handoverKeepsIdAndSlice.watch⟩, ⟨n5cwHandoverUsesId15.watch⟩, ⟨mayAllowUpgrade.watch⟩, ⟨noUpgradeWithoutAtsss.watch⟩, ⟨maSliceOnlyIfAllowedOnBoth.watch⟩, ⟨maOtherAccessSettings.watch⟩, ⟨indicatesSteeringSupport.watch⟩, ⟨indicatesFlowMeasurements.watch⟩, ⟨asksPdnAsMaResource.watch⟩, ⟨includesRdsRequest.watch⟩, ⟨indicatesDnsSecurity.watch⟩, ⟨mayGiveDnsProtocols.watch⟩]
  scenario := establishmentRequest4Scenario
  together := Or.inr (by decide +kernel)

def establishmentRequest5Scenario : List Event :=
  story 1000 "Est5r0x0" (know [isUe, buildsEstablishment, ipCompressionNegotiated, sessionType "IPv4"] ++ lack [] ++ on buildsSmRequest [estIncludes "IP header compression configuration IE"] ++ ends)
  ++ story 1100 "Est5r0x1" (know [isUe, buildsEstablishment, ipCompressionNegotiated, sessionType "IPv6"] ++ lack [] ++ on buildsSmRequest [estIncludes "IP header compression configuration IE"] ++ ends)
  ++ story 1200 "Est5r0x2" (know [isUe, buildsEstablishment, ipCompressionNegotiated, sessionType "IPv4v6"] ++ lack [] ++ on buildsSmRequest [estIncludes "IP header compression configuration IE"] ++ ends)
  ++ story 1300 "Est5r0x3" (know [isUe, buildsEstablishment, ethernetCompressionNegotiated, sessionType "Ethernet"] ++ lack [] ++ on buildsSmRequest [estIncludes "Ethernet header compression configuration IE"] ++ ends)
  ++ story 1400 "Est5r1x0" (know [isUe, buildsEstablishment, tpmicSet] ++ lack [] ++ on buildsSmRequest [estCapability "TPMIC" "Transfer of port management information containers supported"] ++ ends)
  ++ story 1500 "Est5r1x1" (know [isUe, buildsEstablishment, tpmicSet, sessionType "Ethernet"] ++ lack [] ++ on buildsSmRequest [estIncludes "DS-TT Ethernet port MAC address IE"] ++ ends)
  ++ story 1600 "Est5r1x2" (know [isUe, buildsEstablishment, tpmicSet, residenceTimeAvailable] ++ lack [] ++ on buildsSmRequest [estIncludes "UE-DS-TT residence time IE"] ++ ends)
  ++ story 1700 "Est5r1x3" (know [isUe, buildsEstablishment, tpmicSet, portContainerFromDsTt] ++ lack [] ++ on buildsSmRequest [estIncludes "Port management information container IE"] ++ ends)
  ++ story 1800 "Est5r2x0" (know [isUe, buildsEstablishment, supportsSdnaEpc] ++ lack [] ++ on buildsSmRequest [estCapability "SDNAEPC" "supported"] ++ ends)
  ++ story 1900 "Est5r3x0" (know [isUe, buildsEstablishment, supportsRtpmmii] ++ lack [] ++ on buildsSmRequest [estCapability "RTPMMII" "supported"] ++ ends)
  ++ story 2000 "Est5r4x0" (know [isUe, buildsEstablishment, supportsS1, twoOctetRulesInEpco] ++ lack [] ++ on buildsSmRequest [estEpco "QoS rules with the length of two octets support indicator"] ++ ends)
  ++ story 2100 "Est5r4x1" (know [isUe, buildsEstablishment, supportsS1, twoOctetDescriptionsInEpco] ++ lack [] ++ on buildsSmRequest [estEpco "QoS flow descriptions with the length of two octets support indicator"] ++ ends)
  ++ story 2200 "Est5r5x0" (know [isUe, buildsEstablishment, supportsUrspInEps] ++ lack [] ++ on buildsSmRequest [estEpco "URSP provisioning in EPS support indicator"] ++ ends)
  ++ story 2300 "Est5r6x0" (know [isUe, buildsEstablishment, singleRegistration, supportsLocalAddressTft] ++ lack [sessionType "Unstructured"] ++ on buildsSmRequest [estEpco "support of local address in TFT in S1 mode"] ++ ends)
  ++ story 2400 "Est5r7x0" (know [isNetwork, buildsEstablishment, actsForFnRg, sessionType "IPv6"] ++ lack [] ++ on buildsSmRequest [estIncludes "Suggested interface identifier IE"] ++ ends)
  ++ story 2500 "Est5r7x1" (know [isNetwork, buildsEstablishment, actsForFnRg, sessionType "IPv4v6"] ++ lack [] ++ on buildsSmRequest [estIncludes "Suggested interface identifier IE"] ++ ends)
  ++ story 2600 "Est5r8x0" (know [isUe, buildsEstablishment, supportsDnsInPco, sessionType "IPv4"] ++ lack [] ++ on buildsSmRequest [estEpco "DNS server IPv4 address request"] ++ ends)
  ++ story 2700 "Est5r8x1" (know [isUe, buildsEstablishment, supportsDnsInPco, sessionType "IPv4v6"] ++ lack [] ++ on buildsSmRequest [estEpco "DNS server IPv4 address request", estEpco "DNS server IPv6 address request"] ++ ends)
  ++ story 2800 "Est5r8x2" (know [isUe, buildsEstablishment, supportsDnsInPco, sessionType "IPv6"] ++ lack [] ++ on buildsSmRequest [estEpco "DNS server IPv6 address request"] ++ ends)

def establishmentRequest5Subject : Subject where
  title := "5GSM: what the UE puts in the PDU SESSION ESTABLISHMENT REQUEST, part 5"
  members := [⟨includesHeaderCompression.watch⟩, ⟨givesPortManagement.watch⟩, ⟨indicatesSdnaEpc.watch⟩, ⟨indicatesRtpMmii.watch⟩, ⟨indicatesTwoOctetItems.watch⟩, ⟨indicatesUrspInEps.watch⟩, ⟨indicatesLocalAddressTft.watch⟩, ⟨wagfMaySuggestIid.watch⟩, ⟨asksDnsServerAddresses.watch⟩]
  scenario := establishmentRequest5Scenario
  together := Or.inr (by decide +kernel)

def establishmentRequest6Scenario : List Event :=
  story 1000 "Est6r0x0" (know [isUe, buildsEstablishment, supportsUas, forC2] ++ lack [] ++ on buildsSmRequest [estIncludes "Service-level-AA container IE", estIncludes "service-level device ID set to the CAA-level UAV ID"] ++ ends)
  ++ story 1100 "Est6r0x1" (know [isUe, buildsEstablishment, supportsUas, forC2, c2PayloadAvailable] ++ lack [] ++ on buildsSmRequest [estIncludes "service-level-AA payload set to the C2 authorization payload, of type C2 authorization payload"] ++ ends)
  ++ story 1200 "Est6r1x0" (know [isUe, buildsEstablishment, supportsEasRediscovery] ++ lack [] ++ on buildsSmRequest [estEpco "EAS rediscovery support indication"] ++ ends)
  ++ story 1300 "Est6r2x0" (know [isUe, buildsEstablishment, needsPairId] ++ lack [] ++ on buildsSmRequest [estIncludes "PDU session pair ID IE"] ++ ends)
  ++ story 1400 "Est6r2x1" (know [isUe, buildsEstablishment, needsRsn] ++ lack [] ++ on buildsSmRequest [estIncludes "RSN IE"] ++ ends)
  ++ story 1500 "Est6r3x0" (know [isUe, buildsEstablishment, needsPvs] ++ lack [registeredForOnboarding] ++ on buildsSmRequest [estEpco "PVS information request"] ++ ends)
  ++ story 1600 "Est6r4x0" (know [isUe, buildsEstablishment, supportsMacRanges] ++ lack [] ++ on buildsSmRequest [estEpco "MS support of MAC address range in 5GS indicator"] ++ ends)
  ++ story 1700 "Est6r5x0" (know [isUe, buildsEstablishment, supportsUrspReporting, enforcementReportAsked] ++ lack [] ++ on buildsSmRequest [includesUrspReports] ++ ends)
  ++ story 1800 "Est6r6x0" (know [isUe, buildsEstablishment, supportsUas, forUasServices] ++ lack [] ++ on buildsSmRequest [estIncludes "service-level device ID set to the CAA-level UAV ID"] ++ ends)
  ++ story 1900 "Est6r6x1" (know [isUe, buildsEstablishment, supportsUas, forUasServices, ussAddressGiven] ++ lack [] ++ on buildsSmRequest [estIncludes "service-level-AA server address set to the USS address"] ++ ends)
  ++ story 2000 "Est6r6x2" (know [isUe, buildsEstablishment, supportsUas, forUasServices, uuaaPayloadGiven] ++ lack [] ++ on buildsSmRequest [estIncludes "service-level-AA payload type set to UUAA payload", estIncludes "service-level-AA payload set to the UUAA payload"] ++ ends)

def establishmentRequest6Subject : Subject where
  title := "5GSM: what the UE puts in the PDU SESSION ESTABLISHMENT REQUEST, part 6"
  members := [⟨givesC2Container.watch⟩, ⟨indicatesRediscovery.watch⟩, ⟨givesRedundancyIds.watch⟩, ⟨asksPvsInformation.watch⟩, ⟨indicatesMacRanges.watch⟩, ⟨givesEnforcementReports.watch⟩, ⟨givesUuaaContainer.watch⟩]
  scenario := establishmentRequest6Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
