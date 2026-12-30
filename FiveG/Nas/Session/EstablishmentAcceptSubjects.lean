import FiveG.Nas.Session.EstablishmentAccept
import FiveG.Nas.Story

/-! The subjects of EstablishmentAccept.lean: 5GSM: what the SMF puts in the PDU SESSION ESTABLISHMENT ACCEPT (24.501 6.4.1.3). -/
namespace FiveG.Nas

def establishmentAccept1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isNetwork] ++ lack [] ++ on acceptsSession [sendsAccept] ++ ends)
  ++ story 1100 "Est1r1x0" (know [isNetwork, estRequestTypeIs initialEmergency] ++ lack [] ++ on getsEstablishmentRequest [] [checksRestrictions] ++ ends)
  ++ story 1200 "Est1r2x0" (know [isNetwork] ++ lack [] ++ on acceptsSession [accSets "Authorized QoS rules" "the authorized QoS rules of the PDU session", keepsFilterMaximum] ++ ends)
  ++ story 1300 "Est1r3x0" (know [isNetwork] ++ lack [] ++ on acceptsSession [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"] ++ ends)
  ++ story 1400 "Est1r4x0" (know [isNetwork, gbrInRules] ++ lack [] ++ on acceptsSession [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"] ++ ends)
  ++ story 1500 "Est1r4x1" (know [isNetwork, qfiNot5qi] ++ lack [] ++ on acceptsSession [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"] ++ ends)
  ++ story 1600 "Est1r4x2" (know [isNetwork, flowMappable] ++ lack [] ++ on acceptsSession [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"] ++ ends)
  ++ story 1700 "Est1r4x3" (know [isNetwork, relayFlow] ++ lack [] ++ on acceptsSession [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"] ++ ends)
  ++ story 1800 "Est1r5x0" (know [isNetwork, estRequestTypeIs initialEmergency] ++ lack [] ++ on acceptsSession [accSets authorizedDescriptionsIe "by the QoS parameters of emergency services of 23.501 5.16.4"] ++ ends)
  ++ story 1900 "Est1r6x0" (know [isNetwork, interworks] ++ lack [] ++ on acceptsSession [accSets "Mapped EPS bearer contexts" "the EPS bearer contexts mapped from the QoS flows", accSets "EPS bearer identity of the authorized QoS flow descriptions" "that of each QoS flow transferable to EPS", storesFlowAssociations] ++ ends)
  ++ story 2000 "Est1r7x0" (know [isNetwork, sscAsked] ++ lack [emergencySession] ++ on acceptsSession [accSets "Selected SSC mode" "the SSC mode of the request"] ++ ends)
  ++ story 2100 "Est1r7x1" (know [isNetwork] ++ lack [sscAsked, emergencySession] ++ on acceptsSession [accSets "Selected SSC mode" "the default SSC mode of the subscription for the DN, or that of the SMF configuration"] ++ ends)
  ++ story 2200 "Est1r7x2" (know [isNetwork, emergencySession] ++ lack [] ++ on acceptsSession [accSets "Selected SSC mode" "SSC mode 1"] ++ ends)
  ++ story 2300 "Est1r8x0" (know [isNetwork, sessionType "Ethernet"] ++ lack [emergencySession] ++ on acceptsSession [] [accSets "Selected SSC mode" "SSC mode 3"] ++ ends)
  ++ story 2400 "Est1r8x1" (know [isNetwork, sessionType "Unstructured"] ++ lack [emergencySession] ++ on acceptsSession [] [accSets "Selected SSC mode" "SSC mode 3"] ++ ends)
  ++ story 2500 "Est1r9x0" (know [isNetwork] ++ lack [emergencySession, registeredForOnboarding] ++ on acceptsSession [accSets sliceIe "the S-NSSAI of the PDU session", accSets dnnIe "the DNN determined by the AMF"] ++ ends)
  ++ story 2600 "Est1r9x1" (know [isNetwork, mappedSlicesProvided] ++ lack [emergencySession, registeredForOnboarding] ++ on acceptsSession [accSets mappedSliceIe "the mapped S-NSSAI of the PDU session"] ++ ends)
  ++ story 2700 "Est1r10x0" (know [isNetwork, alternativeFromAmf] ++ lack [] ++ on acceptsSession [accSets sliceIe "the alternative S-NSSAI"] ++ ends)

def establishmentAccept1Subject : Subject where
  title := "5GSM: what the SMF puts in the PDU SESSION ESTABLISHMENT ACCEPT, part 1"
  members := [⟨sendsTheAccept.watch⟩, ⟨noRestrictionCheckForEmergency.watch⟩, ⟨givesAuthorizedRules.watch⟩, ⟨mayGiveDescriptions.watch⟩, ⟨givesDescriptionsWhenNeeded.watch⟩, ⟨emergencyQosDescriptions.watch⟩, ⟨givesMappedContexts.watch⟩, ⟨selectsSscMode.watch⟩, ⟨noSscMode3Selected.watch⟩, ⟨givesSliceAndDnn.watch⟩, ⟨alternativeAsSlice.watch⟩]
  scenario := establishmentAccept1Scenario
  together := Or.inr (by decide +kernel)

def establishmentAccept2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isNetwork] ++ lack [] ++ on acceptsSession [accSets "Selected PDU session type" "the PDU session type of the PDU session"] ++ ends)
  ++ story 1100 "Est2r0x1" (know [isNetwork, typeAsked "IPv4v6"] ++ lack [] ++ on acceptsSession [selectsIpVersion] ++ ends)
  ++ story 1200 "Est2r0x2" (know [isNetwork, typeAsked "IPv4v6", limitedToIpv4] ++ lack [] ++ on acceptsSession [accSets smCauseIe "#50"] ++ ends)
  ++ story 1300 "Est2r0x3" (know [isNetwork, typeAsked "IPv4v6", limitedToIpv6] ++ lack [] ++ on acceptsSession [accSets smCauseIe "#51"] ++ ends)
  ++ story 1400 "Est2r1x0" (know [isNetwork, forFnRgByWagf, sessionType "IPv6"] ++ lack [] ++ on acceptsSession [accIncludes "IPv6 link local address of the SMF in the PDU address IE"] ++ ends)
  ++ story 1500 "Est2r1x1" (know [isNetwork, forFnRgByWagf, sessionType "IPv4v6"] ++ lack [] ++ on acceptsSession [accIncludes "IPv6 link local address of the SMF in the PDU address IE"] ++ ends)
  ++ story 1600 "Est2r2x0" (know [isNetwork] ++ lack [] ++ on acceptsSession [accSets "Session-AMBR" "the session-AMBR of the PDU session"] ++ ends)
  ++ story 1700 "Est2r3x0" (know [isNetwork, sessionType "IPv4", capabilityIs "RQoS" "Reflective QoS supported"] ++ lack [] ++ on acceptsSession [takesRqos] ++ ends)
  ++ story 1800 "Est2r3x1" (know [isNetwork, sessionType "IPv6", capabilityIs "RQoS" "Reflective QoS supported"] ++ lack [] ++ on acceptsSession [takesRqos] ++ ends)
  ++ story 1900 "Est2r3x2" (know [isNetwork, sessionType "IPv4v6", capabilityIs "RQoS" "Reflective QoS supported"] ++ lack [] ++ on acceptsSession [takesRqos] ++ ends)
  ++ story 2000 "Est2r3x3" (know [isNetwork, sessionType "Ethernet", capabilityIs "RQoS" "Reflective QoS supported"] ++ lack [] ++ on acceptsSession [takesRqos] ++ ends)
  ++ story 2100 "Est2r3x4" (know [isNetwork, sessionType "IPv4", filterNumberInRequest] ++ lack [] ++ on acceptsSession [takesFilterNumber] ++ ends)
  ++ story 2200 "Est2r3x5" (know [isNetwork, sessionType "IPv6", filterNumberInRequest] ++ lack [] ++ on acceptsSession [takesFilterNumber] ++ ends)
  ++ story 2300 "Est2r3x6" (know [isNetwork, sessionType "IPv4v6", filterNumberInRequest] ++ lack [] ++ on acceptsSession [takesFilterNumber] ++ ends)
  ++ story 2400 "Est2r3x7" (know [isNetwork, sessionType "Ethernet", filterNumberInRequest] ++ lack [] ++ on acceptsSession [takesFilterNumber] ++ ends)
  ++ story 2500 "Est2r3x8" (know [isNetwork, sessionType "IPv4"] ++ lack [filterNumberInRequest] ++ on acceptsSession [takes16Filters] ++ ends)
  ++ story 2600 "Est2r3x9" (know [isNetwork, sessionType "IPv6"] ++ lack [filterNumberInRequest] ++ on acceptsSession [takes16Filters] ++ ends)
  ++ story 2700 "Est2r3x10" (know [isNetwork, sessionType "IPv4v6"] ++ lack [filterNumberInRequest] ++ on acceptsSession [takes16Filters] ++ ends)
  ++ story 2800 "Est2r3x11" (know [isNetwork, sessionType "Ethernet"] ++ lack [filterNumberInRequest] ++ on acceptsSession [takes16Filters] ++ ends)

def establishmentAccept2Subject : Subject where
  title := "5GSM: what the SMF puts in the PDU SESSION ESTABLISHMENT ACCEPT, part 2"
  members := [⟨givesSelectedType.watch⟩, ⟨wagfLinkLocal.watch⟩, ⟨givesSessionAmbr.watch⟩, ⟨takesUeQosCapabilities.watch⟩]
  scenario := establishmentAccept2Scenario
  together := Or.inr (by decide +kernel)

def establishmentAccept3Scenario : List Event :=
  story 1000 "Est3r0x0" (know [isNetwork, sessionType "IPv4", capabilityIs "RQoS" "Reflective QoS supported"] ++ lack [] ++ on acceptsSession [accIncludes "RQ timer IE"] ++ ends)
  ++ story 1100 "Est3r0x1" (know [isNetwork, sessionType "IPv6", capabilityIs "RQoS" "Reflective QoS supported"] ++ lack [] ++ on acceptsSession [accIncludes "RQ timer IE"] ++ ends)
  ++ story 1200 "Est3r0x2" (know [isNetwork, sessionType "IPv4v6", capabilityIs "RQoS" "Reflective QoS supported"] ++ lack [] ++ on acceptsSession [accIncludes "RQ timer IE"] ++ ends)
  ++ story 1300 "Est3r0x3" (know [isNetwork, sessionType "Ethernet", capabilityIs "RQoS" "Reflective QoS supported"] ++ lack [] ++ on acceptsSession [accIncludes "RQ timer IE"] ++ ends)
  ++ story 1400 "Est3r1x0" (know [isNetwork, sessionType "Ethernet", capabilityIs "E8PCPDEI" "supported"] ++ lack [] ++ on acceptsSession [accIncludes "QoS rules with extended 802.1Q C-TAG or S-TAG PCP/DEI packet filter components"] ++ ends)
  ++ story 1500 "Est3r2x0" (know [isNetwork] ++ lack [] ++ on acceptsSession [takesRatesForLifetime] ++ ends)
  ++ story 1600 "Est3r3x0" (know [isNetwork, sessionType "IPv6", capabilityIs "MH6-PDU" "Multi-homed IPv6 PDU session supported"] ++ lack [] ++ on acceptsSession [takesMultiHomed] ++ ends)
  ++ story 1700 "Est3r3x1" (know [isNetwork, sessionType "IPv4v6", capabilityIs "MH6-PDU" "Multi-homed IPv6 PDU session supported"] ++ lack [] ++ on acceptsSession [takesMultiHomed] ++ ends)
  ++ story 1800 "Est3r4x0" (know [isNetwork, sessionType "Ethernet", capabilityIs "EPT-S1" "Ethernet PDN type in S1 mode supported", nwEthernetS1] ++ lack [] ++ on acceptsSession [accSets "EPT-S1 bit of the 5GSM network feature support" "Ethernet PDN type in S1 mode supported"] ++ ends)
  ++ story 1900 "Est3r4x1" (know [isNetwork, ueNapsByAmf, smfSupportsNaps] ++ lack [] ++ on acceptsSession [accSets "NAPS bit of the 5GSM network feature support" "non-3GPP access path switching supported"] ++ ends)
  ++ story 2000 "Est3r5x0" (know [isNetwork, alwaysOnNeeded] ++ lack [] ++ on acceptsSession [accSets alwaysOnIe "Always-on PDU session required"] ++ ends)
  ++ story 2100 "Est3r5x1" (know [isNetwork, alwaysOnAsked] ++ lack [alwaysOnNeeded] ++ on acceptsSession [accSets alwaysOnIe "Always-on PDU session not allowed"] ++ ends)
  ++ story 2200 "Est3r6x0" (know [isNetwork] ++ lack [alwaysOnNeeded, alwaysOnAsked] ++ on acceptsSession [] [accIncludes alwaysOnIe] ++ ends)
  ++ story 2300 "Est3r7x0" (know [isNetwork, maSession] ++ lack [choosesSingleAccess] ++ on acceptsSession [accIncludes "ATSSS container IE"] ++ ends)
  ++ story 2400 "Est3r7x1" (know [isNetwork, upgradeAllowedAsked, choosesMaSession] ++ lack [choosesSingleAccess] ++ on acceptsSession [accIncludes "ATSSS container IE"] ++ ends)
  ++ story 2500 "Est3r8x0" (know [isNetwork, secondAccessNoAtsssUpdate] ++ lack [] ++ on acceptsSession [] [accIncludes "ATSSS container contents"] ++ ends)
  ++ story 2600 "Est3r8x1" (know [isNetwork, upgradeAllowedAsked, choosesSingleAccess] ++ lack [] ++ on acceptsSession [] [accIncludes "ATSSS container IE"] ++ ends)
  ++ story 2700 "Est3r9x0" (know [isNetwork, controlPlaneOnlyDecided] ++ lack [] ++ on acceptsSession [accIncludes "Control plane only indication"] ++ ends)
  ++ story 2800 "Est3r10x0" (know [isNetwork, ipCompressionAsked, smfIpCompression] ++ lack [] ++ on acceptsSession [accIncludes "IP header compression configuration IE"] ++ ends)
  ++ story 2900 "Est3r10x1" (know [isNetwork, ethernetCompressionAsked, smfEthernetCompression] ++ lack [] ++ on acceptsSession [accIncludes "Ethernet header compression configuration IE"] ++ ends)

def establishmentAccept3Subject : Subject where
  title := "5GSM: what the SMF puts in the PDU SESSION ESTABLISHMENT ACCEPT, part 3"
  members := [⟨mayGiveRqTimerInAccept.watch⟩, ⟨mayGiveExtendedTagFilters.watch⟩, ⟨keepsIntegrityRates.watch⟩, ⟨takesMultiHoming.watch⟩, ⟨givesNetworkFeatures.watch⟩, ⟨answersAlwaysOn.watch⟩, ⟨noAlwaysOnIeUnasked.watch⟩, ⟨givesAtsssContainer.watch⟩, ⟨noAtsssWhenNotNeeded.watch⟩, ⟨givesControlPlaneOnly.watch⟩, ⟨answersHeaderCompression.watch⟩]
  scenario := establishmentAccept3Scenario
  together := Or.inr (by decide +kernel)

def establishmentAccept4Scenario : List Event :=
  story 1000 "Est4r0x0" (know [isNetwork, mbsJoinAsked, someJoinAllowed] ++ lack [] ++ on acceptsSession [accIncludes "TMGI of each multicast MBS session allowed, with MBS decision MBS join is accepted"] ++ ends)
  ++ story 1100 "Est4r0x1" (know [isNetwork, mbsJoinAsked, someJoinAllowed, mbsSecured] ++ lack [] ++ on acceptsSession [accIncludes "MBS security container in the Received MBS information"] ++ ends)
  ++ story 1200 "Est4r0x2" (know [isNetwork, mbsJoinAsked, someJoinAllowed, multicastFlowsNeeded] ++ lack [] ++ on acceptsSession [accSets authorizedDescriptionsIe "with QoS flows dedicated to multicast"] ++ ends)
  ++ story 1300 "Est4r0x3" (know [isNetwork, mbsJoinAsked, someJoinRefused] ++ lack [] ++ on acceptsSession [accIncludes "TMGI of each multicast MBS session refused, with MBS decision MBS join is rejected and the rejection cause"] ++ ends)
  ++ story 1400 "Est4r0x4" (know [isNetwork, mbsJoinAsked, sourceIpAsked] ++ lack [] ++ on acceptsSession [accIncludes "Source and Destination IP address information with the TMGI"] ++ ends)
  ++ story 1500 "Est4r1x0" (know [isNetwork, mbsJoinAsked, someJoinAllowed] ++ lack [] ++ on acceptsSession [accIncludes "MBS start time"] ++ ends)
  ++ story 1600 "Est4r1x1" (know [isNetwork, mbsJoinAsked, refusedNotStarted] ++ lack [] ++ on acceptsSession [accIncludes "MBS back-off timer value"] ++ ends)
  ++ story 1700 "Est4r1x2" (know [isNetwork, mbsJoinAsked] ++ lack [] ++ on acceptsSession [accIncludes "MBS service area of each multicast MBS session"] ++ ends)
  ++ story 1800 "Est4r2x0" (know [isNetwork, estRequestTypeIs existingSession] ++ lack [asksHandover, asksEpsTransfer] ++ on getsEstablishmentRequest [] [performsNsac] ++ ends)
  ++ story 1900 "Est4r2x1" (know [isNetwork, estRequestTypeIs existingSession, asksEpsTransfer, epsCountingNeeded] ++ lack [asksHandover] ++ on getsEstablishmentRequest [] [performsNsac] ++ ends)
  ++ story 2000 "Est4r3x0" (know [isNetwork, movesToNon3gpp, mbsAssociated] ++ lack [] ++ on acceptsSession [takesRemovedFromMbs] ++ ends)
  ++ story 2100 "Est4r4x0" (know [isNetwork, requestHas "service-level device ID set to the CAA-level UAV ID", uuaaSucceededByUasNf] ++ lack [] ++ on acceptsSession [storesUuaaResult, accIncludes "service-level-AA response with SLAR set to successful", accIncludes "service-level device ID set to the CAA-level UAV ID"] ++ ends)
  ++ story 2200 "Est4r4x1" (know [isNetwork, requestHas "service-level device ID set to the CAA-level UAV ID", uuaaSucceededByUasNf, uasPayload] ++ lack [] ++ on acceptsSession [accIncludes "service-level-AA payload received"] ++ ends)
  ++ story 2300 "Est4r4x2" (know [isNetwork, requestHas "service-level device ID set to the CAA-level UAV ID", uuaaSucceededByUasNf, payloadTypeFromUasNf] ++ lack [] ++ on acceptsSession [accIncludes "service-level-AA payload type received"] ++ ends)
  ++ story 2400 "Est4r5x0" (know [isNetwork, c2Accepted] ++ lack [] ++ on acceptsSession [accIncludes "service-level-AA response with C2AR set to successful"] ++ ends)
  ++ story 2500 "Est4r5x1" (know [isNetwork, c2Accepted, uasPayload] ++ lack [] ++ on acceptsSession [accIncludes "service-level-AA payload received"] ++ ends)
  ++ story 2600 "Est4r5x2" (know [isNetwork, c2Accepted, payloadTypeFromUasNf] ++ lack [] ++ on acceptsSession [accIncludes "service-level-AA payload type received"] ++ ends)
  ++ story 2700 "Est4r5x3" (know [isNetwork, c2Accepted, caaUavId] ++ lack [] ++ on acceptsSession [accIncludes "service-level device ID set to the CAA-level UAV ID"] ++ ends)
  ++ story 2800 "Est4r6x0" (know [isNetwork, isOnboardingSession] ++ lack [] ++ on acceptsSession [accEpco "PVS IP addresses or names of the DNN and S-NSSAI of the PDU session"] ++ ends)
  ++ story 2900 "Est4r6x1" (know [isNetwork, forSnpnConfiguration, requestHas "PVS information request"] ++ lack [] ++ on acceptsSession [accEpco "PVS IP addresses or names of the DNN and S-NSSAI of the PDU session"] ++ ends)

def establishmentAccept4Subject : Subject where
  title := "5GSM: what the SMF puts in the PDU SESSION ESTABLISHMENT ACCEPT, part 4"
  members := [⟨answersMbsJoinInAccept.watch⟩, ⟨mayGiveMbsDetailsInAccept.watch⟩, ⟨nsacOnlyForSomeExisting.watch⟩, ⟨removesFromMbsAtHandover.watch⟩, ⟨givesUuaaOutcome.watch⟩, ⟨givesC2Outcome.watch⟩, ⟨mayGivePvs.watch⟩]
  scenario := establishmentAccept4Scenario
  together := Or.inr (by decide +kernel)

def establishmentAccept5Scenario : List Event :=
  story 1000 "Est5r0x0" (know [isNetwork, forAuthCredentials, requestHas "PVS information request"] ++ lack [] ++ on acceptsSession [accEpco "PVS IP addresses or names of the PDU session per subscribed DNN and S-NSSAI"] ++ ends)
  ++ story 1100 "Est5r0x1" (know [isNetwork, forNssaaCredentials, requestHas "PVS information request"] ++ lack [] ++ on acceptsSession [accEpco "PVS IP addresses or names of the PDU session per subscribed S-NSSAI"] ++ ends)
  ++ story 1200 "Est5r1x0" (know [isNetwork, requestHas "ECS configuration information provisioning support indicator"] ++ lack [] ++ on acceptsSession [accEpco "ECS addresses or FQDNs with an ECSP identifier"] ++ ends)
  ++ story 1300 "Est5r2x0" (know [isNetwork, needsDnsServers, requestHas "DNS server IPv4 address request"] ++ lack [] ++ on acceptsSession [accEpco "DNS server addresses"] ++ ends)
  ++ story 1400 "Est5r2x1" (know [isNetwork, needsDnsServers, requestHas "DNS server IPv6 address request"] ++ lack [] ++ on acceptsSession [accEpco "DNS server addresses"] ++ ends)
  ++ story 1500 "Est5r3x0" (know [isNetwork, rdsAccepted] ++ lack [] ++ on acceptsSession [accEpco "Reliable Data Service accepted indicator"] ++ ends)
  ++ story 1600 "Est5r4x0" (know [isNetwork, requestHas "DNS server security information indicator", enforcesDnsTls] ++ lack [] ++ on acceptsSession [accEpco "DNS server security information"] ++ ends)
  ++ story 1700 "Est5r5x0" (know [isNetwork, imsSignallingFlow, requestHas "P-CSCF IPv6 address request"] ++ lack [] ++ on acceptsSession [accEpco "P-CSCF IP addresses"] ++ ends)
  ++ story 1800 "Est5r5x1" (know [isNetwork, imsSignallingFlow, requestHas "P-CSCF IPv4 address request"] ++ lack [] ++ on acceptsSession [accEpco "P-CSCF IP addresses"] ++ ends)
  ++ story 1900 "Est5r6x0" (know [isNetwork, supportsEdc, edcAllowed] ++ lack [] ++ on acceptsSession [accEpco "EDC usage allowed indicator"] ++ ends)
  ++ story 2000 "Est5r6x1" (know [isNetwork, supportsEdc, edcRequired] ++ lack [] ++ on acceptsSession [accEpco "EDC usage required indicator"] ++ ends)
  ++ story 2100 "Est5r7x0" (know [isNetwork, requestHas "MS support of MAC address range in 5GS indicator"] ++ lack [] ++ on acceptsSession [takesMacRanges] ++ ends)
  ++ story 2200 "Est5r7x1" (know [isNetwork, requestHas "MS support of MAC address range in 5GS indicator", smfSupportsMacRanges] ++ lack [] ++ on acceptsSession [accEpco "Network support of MAC address range in 5GS indicator"] ++ ends)
  ++ story 2300 "Est5r8x0" (know [isNetwork, includingDescriptions, decidesN3qai] ++ lack [] ++ on acceptsSession [accIncludes "N3QAI IE"] ++ ends)
  ++ story 2400 "Est5r9x0" (know [isNetwork, supportsUrspInEps, requestHas "URSP provisioning in EPS support indicator"] ++ lack [] ++ on acceptsSession [accEpco "URSP provisioning in EPS support indicator"] ++ ends)
  ++ story 2500 "Est5r10x0" (know [isNetwork, protocolDescriptionDecided] ++ lack [] ++ on acceptsSession [accIncludes "Protocol description IE"] ++ ends)
  ++ story 2600 "Est5r10x1" (know [isNetwork, l4sDecided] ++ lack [] ++ on acceptsSession [accIncludes "ECN marking for L4S indication IE"] ++ ends)
  ++ story 2700 "Est5r10x2" (know [isNetwork, capabilityIs "RTPMMII" "supported"] ++ lack [] ++ on acceptsSession [accIncludes "(S)RTP multiplexed media packet filter component in the QoS rules"] ++ ends)

def establishmentAccept5Subject : Subject where
  title := "5GSM: what the SMF puts in the PDU SESSION ESTABLISHMENT ACCEPT, part 5"
  members := [⟨shouldGivePvsForCredentials.watch⟩, ⟨mayGiveEcs.watch⟩, ⟨givesDnsServersInAccept.watch⟩, ⟨givesRdsAccepted.watch⟩, ⟨mayEnforceDnsTls.watch⟩, ⟨givesPcscf.watch⟩, ⟨givesEdcUsage.watch⟩, ⟨answersMacRanges.watch⟩, ⟨givesN3qaiWithDescriptions.watch⟩, ⟨echoesUrspInEps.watch⟩, ⟨mayGiveSetHandling.watch⟩]
  scenario := establishmentAccept5Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
