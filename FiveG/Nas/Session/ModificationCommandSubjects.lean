import FiveG.Nas.Session.ModificationCommand
import FiveG.Nas.Story

/-! The subjects of the start of the network-requested PDU session modification: what the PDU SESSION MODIFICATION COMMAND carries, and when (24.501 6.3.2.2). -/
namespace FiveG.Nas

def mc1Scenario : List Event :=
  story 1000 "Mcar0x0" (know [isNetwork] ++ on buildsModificationCommand [sendsSmMessage modificationCommandName, starts t3591] ++ ends)
  ++   story 2000 "Mcar1x0" (know [isNetwork, rulesModified] ++ on buildsModificationCommand [commandHas authorizedRulesIe "the authorized QoS rules of the PDU session"] ++ ends)
  ++   story 2100 "Mcar1x1" (know [isNetwork, rulesToSync] ++ on buildsModificationCommand [commandHas authorizedRulesIe "the authorized QoS rules of the PDU session"] ++ ends)
  ++   story 2200 "Mcar1x2" (know [isNetwork, descriptionsModified] ++ on buildsModificationCommand [commandHas authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"] ++ ends)
  ++   story 2300 "Mcar1x3" (know [isNetwork, descriptionsToSync] ++ on buildsModificationCommand [commandHas authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"] ++ ends)
  ++   story 3000 "Mcar2x0" (know [isNetwork] ++ on buildsModificationCommand [smDeed "packet filters of the authorized QoS rules no more than the UE supports for the PDU session"] ++ ends)
  ++   story 4000 "Mcar3x0" (know [isNetwork, segregationAsked, dedicatedFlowPossible] ++ on buildsModificationCommand [bindsSegregated "a dedicated QoS flow"] ++ ends)
  ++   story 5000 "Mcar4x0" (know [isNetwork, segregationAsked] ++ lack [dedicatedFlowPossible] ++ on buildsModificationCommand [bindsSegregated "an existing QoS flow"] ++ ends)
  ++   story 6000 "Mcar5x0" (know [isNetwork, segregationAsked, dedicatedFlowPossible] ++ on buildsModificationCommand [] [bindsSegregated "an existing QoS flow"] ++ ends)
  ++   story 7000 "Mcar6x0" (know [isNetwork, segregationAsked] ++ on buildsModificationCommand [smDeed "at most one dedicated QoS flow for traffic segregation"] ++ ends)
  ++   story 7100 "Mcar6x1" (know [isNetwork, segregationOfSeveral] ++ on buildsModificationCommand [smDeed "all the segregated service data flows bound to a single QoS flow"] ++ ends)
  ++   story 8000 "Mcar7x0" (know [isNetwork, allowsSegregation] ++ on buildsModificationCommand [smDeed "new authorized QoS rule for the segregated service data flows", smDeed "their packet filters deleted from the other authorized QoS rules"] ++ ends)

def mc1Subject : Subject where
  title := "5GSM: the network-requested modification command, part 1"
  members := [⟨sendsModificationCommand.watch⟩, ⟨givesChangedQos.watch⟩, ⟨filtersWithinUeMaximum.watch⟩, ⟨mayBindToDedicatedFlow.watch⟩, ⟨mayBindToExistingFlow.watch⟩, ⟨existingFlowOnlyIfNoDedicated.watch⟩, ⟨oneFlowForSegregation.watch⟩, ⟨ruleForSegregatedFlows.watch⟩]
  scenario := mc1Scenario
  together := Or.inr (by decide +kernel)

def mc2Scenario : List Event :=
  story 1000 "Mcbr0x0" (know [isNetwork, newRuleForNewFlow, gbrFlow] ++ on buildsModificationCommand [commandHas authorizedDescriptionsIe "the description of the new QoS flow"] ++ ends)
  ++   story 1100 "Mcbr0x1" (know [isNetwork, newRuleForNewFlow, qfiNot5qi] ++ on buildsModificationCommand [commandHas authorizedDescriptionsIe "the description of the new QoS flow"] ++ ends)
  ++   story 1200 "Mcbr0x2" (know [isNetwork, newRuleForNewFlow, mappableToEps] ++ on buildsModificationCommand [commandHas authorizedDescriptionsIe "the description of the new QoS flow"] ++ ends)
  ++   story 1300 "Mcbr0x3" (know [isNetwork, newRuleForNewFlow, forRelaying] ++ on buildsModificationCommand [commandHas authorizedDescriptionsIe "the description of the new QoS flow"] ++ ends)
  ++   story 2000 "Mcbr1x0" (know [isNetwork, ambrModified] ++ on buildsModificationCommand [commandHas "Session-AMBR" "the session-AMBR of the PDU session"] ++ ends)
  ++   story 2100 "Mcbr1x1" (know [isNetwork, interworks, mappedModified] ++ on buildsModificationCommand [commandHas "Mapped EPS bearer contexts" "the mapped EPS bearer contexts of the PDU session"] ++ ends)
  ++   story 2200 "Mcbr1x2" (know [isNetwork, associationChanged] ++ on buildsModificationCommand [commandHas "EPS bearer identity parameter of the Authorized QoS flow descriptions" "the new EPS bearer identity of the QoS flow"] ++ ends)
  ++   story 3000 "Mcbr2x0" (know [isNetwork, triggeredByUe, capabilityIs "RQoS" "supported"] ++ on buildsModificationCommand [setsSm "reflective QoS of the UE for the PDU session" "supported"] ++ ends)
  ++   story 3100 "Mcbr2x1" (know [isNetwork, triggeredByUe, capabilityIs "RQoS" "not supported"] ++ on buildsModificationCommand [setsSm "reflective QoS of the UE for the PDU session" "not supported"] ++ ends)
  ++   story 3200 "Mcbr2x2" (know [isNetwork, triggeredByUe, capabilityIs "MH6-PDU" "supported"] ++ on buildsModificationCommand [setsSm "multiple IPv6 prefixes of the PDU session" "supported"] ++ ends)
  ++   story 3300 "Mcbr2x3" (know [isNetwork, triggeredByUe, capabilityIs "MH6-PDU" "not supported"] ++ on buildsModificationCommand [setsSm "multiple IPv6 prefixes of the PDU session" "not supported"] ++ ends)
  ++   story 4000 "Mcbr3x0" (know [isNetwork, rqosConsidered] ++ on buildsModificationCommand [commandHas "RQ timer" "an RQ timer value"] ++ ends)
  ++   story 5000 "Mcbr4x0" (know [isNetwork] ++ lack [rqosConsidered] ++ on buildsModificationCommand [] [commandHas "RQ timer" "an RQ timer value"] ++ ends)
  ++   story 6000 "Mcbr5x0" (know [isNetwork, portInfoToDeliver, tpmicSet] ++ on buildsModificationCommand [commandHas "Port management information container" ""] ++ ends)

def mc2Subject : Subject where
  title := "5GSM: the network-requested modification command, part 2"
  members := [⟨describesNewFlow.watch⟩, ⟨givesChangedParameters.watch⟩, ⟨learnsCapabilityOfRequest.watch⟩, ⟨mayGiveRqTimer.watch⟩, ⟨noRqTimerWithoutRqos.watch⟩, ⟨givesPortContainer.watch⟩]
  scenario := mc2Scenario
  together := Or.inr (by decide +kernel)

def mc3Scenario : List Event :=
  story 1000 "Mccr0x0" (know [isNetwork, firstAfterS1, ipOrEthernet, filterNumberInRequest] ++ on buildsModificationCommand [setsSm "maximum number of packet filters of the UE for the PDU session" "the number in the request"] ++ ends)
  ++   story 1100 "Mccr0x1" (know [isNetwork, firstAfterS1] ++ lack [filterNumberInRequest] ++ on buildsModificationCommand [considers16Filters] ++ ends)
  ++   story 1200 "Mccr0x2" (know [isNetwork, firstAfterS1] ++ lack [ipOrEthernet] ++ on buildsModificationCommand [considers16Filters] ++ ends)
  ++   story 1300 "Mccr0x3" (know [isNetwork, firstAfterS1] ++ on buildsModificationCommand [setsSm "maximum data rates of the UE for user-plane integrity protection" "valid for the lifetime of the PDU session"] ++ ends)
  ++   story 1400 "Mccr0x4" (know [isNetwork, firstAfterS1, alwaysOnNeeded] ++ on buildsModificationCommand [commandHas alwaysOnIe "Always-on PDU session required"] ++ ends)
  ++   story 1500 "Mccr0x5" (know [isNetwork, firstAfterS1, alwaysOnAsked] ++ lack [alwaysOnNeeded] ++ on buildsModificationCommand [commandHas alwaysOnIe "Always-on PDU session not allowed"] ++ ends)
  ++   story 1600 "Mccr0x6" (know [isNetwork, firstAfterS1, indicatedEdc, edcAllowed] ++ on buildsModificationCommand [commandHas epcoIe "EDC usage allowed indicator"] ++ ends)
  ++   story 1700 "Mccr0x7" (know [isNetwork, firstAfterS1, indicatedEdc, edcRequired] ++ on buildsModificationCommand [commandHas epcoIe "EDC usage required indicator"] ++ ends)
  ++   story 2000 "Mccr1x0" (know [isNetwork, firstAfterS1] ++ lack [alwaysOnNeeded, alwaysOnAsked, urllcFlowCreated] ++ on buildsModificationCommand [] [commandHas alwaysOnIe "Always-on PDU session not allowed", commandHas alwaysOnIe "Always-on PDU session required"] ++ ends)
  ++   story 3000 "Mccr2x0" (know [isNetwork, urllcFlowCreated] ++ lack [alwaysOnRequiredGiven] ++ on buildsModificationCommand [commandHas alwaysOnIe "Always-on PDU session required"] ++ ends)
  ++   story 4000 "Mccr3x0" (know [isNetwork, firstAfterS1, single3gppIp, singleAccessIp] ++ on buildsModificationCommand [commandHas "Protocol description" ""] ++ ends)
  ++   story 4100 "Mccr3x1" (know [isNetwork, singleAccessIp, descriptionByPolicy] ++ on buildsModificationCommand [commandHas "Protocol description" ""] ++ ends)
  ++   story 5000 "Mccr4x0" (know [isNetwork] ++ lack [singleAccessIp] ++ on buildsModificationCommand [] [commandHas "Protocol description" ""] ++ ends)

def mc3Subject : Subject where
  title := "5GSM: the network-requested modification command, part 3"
  members := [⟨firstModificationAfterS1.watch⟩, ⟨noAlwaysOnUnasked.watch⟩, ⟨alwaysOnForUrllc.watch⟩, ⟨mayGiveProtocolDescription.watch⟩, ⟨noProtocolDescriptionOtherwise.watch⟩]
  scenario := mc3Scenario
  together := Or.inr (by decide +kernel)

def mc4Scenario : List Event :=
  story 1000 "Mcdr0x0" (know [isNetwork, triggeredByUe, joinAsked, joinAllowed] ++ on buildsModificationCommand [commandHas mbsContainerIe "TMGI of each multicast MBS session allowed, with the MBS decision MBS join is accepted"] ++ ends)
  ++   story 1100 "Mcdr0x1" (know [isNetwork, triggeredByUe, joinAsked, joinAllowed, mbsSecured] ++ on buildsModificationCommand [commandHas mbsContainerIe "MBS security container for each session protected"] ++ ends)
  ++   story 1200 "Mcdr0x2" (know [isNetwork, triggeredByUe, joinAsked, joinAllowed, noMulticastFlows] ++ on buildsModificationCommand [commandHas authorizedDescriptionsIe "separate QoS flows dedicated for multicast"] ++ ends)
  ++   story 1300 "Mcdr0x3" (know [isNetwork, triggeredByUe, joinAsked, joinAllowed, wantsMulticastFlows] ++ on buildsModificationCommand [commandHas authorizedDescriptionsIe "separate QoS flows dedicated for multicast"] ++ ends)
  ++   story 1400 "Mcdr0x4" (know [isNetwork, triggeredByUe, joinAsked, joinRefused] ++ on buildsModificationCommand [commandHas mbsContainerIe "TMGI of each multicast MBS session refused, with the MBS decision MBS join is rejected and the rejection cause"] ++ ends)
  ++   story 1500 "Mcdr0x5" (know [isNetwork, triggeredByUe, joinAsked, sourceSpecific] ++ on buildsModificationCommand [commandHas mbsContainerIe "Source and Destination IP address information with the TMGI"] ++ ends)
  ++   story 2000 "Mcdr1x0" (know [isNetwork, triggeredByUe, joinAsked, joinAllowed] ++ on buildsModificationCommand [commandHas mbsContainerIe "MBS start time"] ++ ends)
  ++   story 2100 "Mcdr1x1" (know [isNetwork, triggeredByUe, joinAsked, refusedNotStarted] ++ on buildsModificationCommand [commandHas mbsContainerIe "MBS back-off timer value"] ++ ends)
  ++   story 2200 "Mcdr1x2" (know [isNetwork, triggeredByUe, joinAsked] ++ on buildsModificationCommand [commandHas mbsContainerIe "MBS service area of each multicast MBS session, by MBS TAI list, NR CGI list or both"] ++ ends)
  ++   story 3000 "Mcdr2x0" (know [isNetwork, triggeredByUe, joinAsked, joinRefused] ++ lack [refusedNotStarted] ++ on buildsModificationCommand [] [commandHas mbsContainerIe "MBS back-off timer value"] ++ ends)
  ++   story 4000 "Mcdr3x0" (know [isNetwork, removesFromMbs] ++ on buildsModificationCommand [commandHas mbsContainerIe "ID of each multicast MBS session left, with the MBS decision Remove UE from multicast MBS session and the reason as rejection cause"] ++ ends)
  ++   story 4100 "Mcdr3x1" (know [isNetwork, triggeredByUe, leaveAsked] ++ on buildsModificationCommand [commandHas mbsContainerIe "ID of each multicast MBS session left, with the MBS decision Remove UE from multicast MBS session and the reason as rejection cause"] ++ ends)
  ++   story 4200 "Mcdr3x2" (know [isNetwork, removesFromMbs, mbsReleased] ++ on buildsModificationCommand [commandHas mbsContainerIe "rejection cause multicast MBS session is released"] ++ ends)
  ++   story 5000 "Mcdr4x0" (know [isNetwork, removesFromMbs] ++ on buildsModificationCommand [commandHas mbsContainerIe "updated MBS service area", commandHas authorizedDescriptionsIe "deletion of the QoS flows for multicast"] ++ ends)
  ++   story 5100 "Mcdr4x1" (know [isNetwork, triggeredByUe, leaveAsked] ++ on buildsModificationCommand [commandHas mbsContainerIe "updated MBS service area", commandHas authorizedDescriptionsIe "deletion of the QoS flows for multicast"] ++ ends)

def mc4Subject : Subject where
  title := "5GSM: the network-requested modification command, part 4"
  members := [⟨answersMbsJoin.watch⟩, ⟨mayGiveMbsDetails.watch⟩, ⟨noMbsBackOffOtherwise.watch⟩, ⟨tellsMbsRemoval.watch⟩, ⟨mayUpdateAtRemoval.watch⟩]
  scenario := mc4Scenario
  together := Or.inr (by decide +kernel)

def mc5Scenario : List Event :=
  story 1000 "Mcer0x0" (know [isNetwork, updatesMbsSecurity] ++ on buildsModificationCommand [commandHas mbsContainerIe "multicast MBS session ID and MBS security container, with the MBS decision MBS security information update"] ++ ends)
  ++   story 1100 "Mcer0x1" (know [isNetwork, updatesMbsArea] ++ on buildsModificationCommand [commandHas mbsContainerIe "multicast MBS session ID and updated MBS service area, with the MBS decision MBS service area update"] ++ ends)
  ++   story 2000 "Mcer1x0" (know [isNetwork, updatesAtsss] ++ on buildsModificationCommand [commandHas "ATSSS container" "the updates of ATSSS parameters of 24.193 5.2.4"] ++ ends)
  ++   story 3000 "Mcer2x0" (know [isNetwork, sscMode 3, relocatesSsc3] ++ on buildsModificationCommand [commandHas smCauseIe "#39"] ++ ends)
  ++   story 3100 "Mcer2x1" (know [isNetwork, sscMode 3, reestablishesOnAlternative] ++ on buildsModificationCommand [commandHas smCauseIe "#39", commandHas alternativeIe ""] ++ ends)
  ++   story 3200 "Mcer2x2" (know [isNetwork, sscMode 3, reestablishesOnReplaced] ++ on buildsModificationCommand [commandHas smCauseIe "#39", commandHas alternativeIe "the replaced S-NSSAI"] ++ ends)
  ++   story 4000 "Mcer3x0" (know [isNetwork, sscMode 3, relocatesSsc3] ++ on buildsModificationCommand [commandHas epcoIe "PDU session address lifetime"] ++ ends)
  ++   story 5000 "Mcer4x0" (know [isNetwork] ++ lack [relocatesSsc3] ++ on buildsModificationCommand [] [commandHas epcoIe "PDU session address lifetime"] ++ ends)
  ++   story 6000 "Mcer5x0" (know [isNetwork, cpCiotSession, ipCompressionAsked, smfIpCompression] ++ on buildsModificationCommand [commandHas "IP header compression configuration" ""] ++ ends)
  ++   story 6100 "Mcer5x1" (know [isNetwork, cpCiotSession, ethernetCompressionAsked, smfEthernetCompression] ++ on buildsModificationCommand [commandHas "Ethernet header compression configuration" ""] ++ ends)
  ++   story 7000 "Mcer6x0" (know [isNetwork] ++ lack [cpCiotSession] ++ on buildsModificationCommand [] [commandHas "IP header compression configuration" ""] ++ ends)
  ++   story 7100 "Mcer6x1" (know [isNetwork] ++ lack [ipCompressionAsked] ++ on buildsModificationCommand [] [commandHas "IP header compression configuration" ""] ++ ends)
  ++   story 7200 "Mcer6x2" (know [isNetwork] ++ lack [smfIpCompression] ++ on buildsModificationCommand [] [commandHas "IP header compression configuration" ""] ++ ends)
  ++   story 7300 "Mcer6x3" (know [isNetwork] ++ lack [cpCiotSession] ++ on buildsModificationCommand [] [commandHas "Ethernet header compression configuration" ""] ++ ends)
  ++   story 7400 "Mcer6x4" (know [isNetwork] ++ lack [ethernetCompressionAsked] ++ on buildsModificationCommand [] [commandHas "Ethernet header compression configuration" ""] ++ ends)
  ++   story 7500 "Mcer6x5" (know [isNetwork] ++ lack [smfEthernetCompression] ++ on buildsModificationCommand [] [commandHas "Ethernet header compression configuration" ""] ++ ends)

def mc5Subject : Subject where
  title := "5GSM: the network-requested modification command, part 5"
  members := [⟨updatesMbsSession.watch⟩, ⟨givesAtsssUpdate.watch⟩, ⟨asksSsc3Reactivation.watch⟩, ⟨mayGiveAddressLifetime.watch⟩, ⟨noAddressLifetimeOtherwise.watch⟩, ⟨mayRenegotiateCompression.watch⟩, ⟨noCompressionRenegotiationOtherwise.watch⟩]
  scenario := mc5Scenario
  together := Or.inr (by decide +kernel)

def mc6Scenario : List Event :=
  story 1000 "Mcfr0x0" (know [isNetwork, withC2Authorization] ++ on buildsModificationCommand [commandHas slaaContainer "service-level-AA response with C2AR C2 authorization was successful"] ++ ends)
  ++   story 1100 "Mcfr0x1" (know [isNetwork, withC2Authorization, uasPayload] ++ on buildsModificationCommand [commandHas slaaContainer "service-level-AA payload of the UAS-NF"] ++ ends)
  ++   story 1200 "Mcfr0x2" (know [isNetwork, withC2Authorization, uasPayloadType] ++ on buildsModificationCommand [commandHas slaaContainer "service-level-AA payload type of the UAS-NF"] ++ ends)
  ++   story 1300 "Mcfr0x3" (know [isNetwork, withC2Authorization, caaUavId] ++ on buildsModificationCommand [commandHas slaaContainer "service-level device ID set to the CAA-level UAV ID"] ++ ends)
  ++   story 2000 "Mcfr1x0" (know [isNetwork, uuaaReauthenticated] ++ on buildsModificationCommand [commandHas slaaContainer "service-level-AA response with SLAR successful"] ++ ends)
  ++   story 2100 "Mcfr1x1" (know [isNetwork, uuaaReauthenticated, caaUavId] ++ on buildsModificationCommand [commandHas slaaContainer "service-level device ID set to the CAA-level UAV ID"] ++ ends)
  ++   story 2200 "Mcfr1x2" (know [isNetwork, uuaaReauthenticated, uasPayload] ++ on buildsModificationCommand [commandHas slaaContainer "service-level-AA payload of the UAS-NF"] ++ ends)
  ++   story 2300 "Mcfr1x3" (know [isNetwork, uuaaReauthenticated, uasPayloadType] ++ on buildsModificationCommand [commandHas slaaContainer "service-level-AA payload type of the UAS-NF"] ++ ends)
  ++   story 3000 "Mcfr2x0" (know [isNetwork, givesEcsInCommand] ++ on buildsModificationCommand [commandHas epcoIe "an ECS IPv4 or IPv6 address or FQDN, and an ECSP identifier with it"] ++ ends)
  ++   story 4000 "Mcfr3x0" (know [isNetwork, needsDns, dnsAsked] ++ on buildsModificationCommand [commandHas epcoIe "DNS server IPv4 or IPv6 addresses"] ++ ends)
  ++   story 5000 "Mcfr4x0" (know [isNetwork, triggersRediscovery, indicatedRediscovery] ++ on buildsModificationCommand [commandHas epcoIe "EAS rediscovery indication"] ++ ends)
  ++   story 6000 "Mcfr5x0" (know [isNetwork, triggersRediscovery] ++ lack [impactIpv4Supported] ++ on buildsModificationCommand [] [commandHas epcoIe "EAS rediscovery indication with impacted EAS IPv4 address range"] ++ ends)
  ++   story 6100 "Mcfr5x1" (know [isNetwork, triggersRediscovery] ++ lack [impactIpv6Supported] ++ on buildsModificationCommand [] [commandHas epcoIe "EAS rediscovery indication with impacted EAS IPv6 address range"] ++ ends)
  ++   story 6200 "Mcfr5x2" (know [isNetwork, triggersRediscovery] ++ lack [impactFqdnSupported] ++ on buildsModificationCommand [] [commandHas epcoIe "EAS rediscovery indication with impacted EAS FQDN"] ++ ends)
  ++   story 7000 "Mcfr6x0" (know [isNetwork, pcscfGiven, pcscfRestoration] ++ on buildsModificationCommand [commandHas epcoIe "P-CSCF addresses as 23.380 5.8.2.2 says"] ++ ends)

def mc6Subject : Subject where
  title := "5GSM: the network-requested modification command, part 6"
  members := [⟨givesC2Result.watch⟩, ⟨givesUuaaResult.watch⟩, ⟨ecsContent.watch⟩, ⟨givesDnsServers.watch⟩, ⟨givesRediscovery.watch⟩, ⟨rediscoveryImpactSupported.watch⟩, ⟨restoresPcscf.watch⟩]
  scenario := mc6Scenario
  together := Or.inr (by decide +kernel)

def mc7Scenario : List Event :=
  story 1000 "Mcgr0x0" (know [isNetwork, retainedOnAlternative] ++ on buildsModificationCommand [commandHas alternativeIe ""] ++ ends)
  ++   story 1100 "Mcgr0x1" (know [isNetwork, retainedOnReplaced] ++ on buildsModificationCommand [commandHas alternativeIe "the replaced S-NSSAI"] ++ ends)
  ++   story 2000 "Mcgr1x0" (know [isNetwork, givesN3qai] ++ on buildsModificationCommand [commandHas "N3QAI" ""] ++ ends)
  ++   story 3000 "Mcgr2x0" (know [isNetwork, indicatedSrtp] ++ on buildsModificationCommand [commandHas authorizedRulesIe "(S)RTP multiplexed media packet filter component"] ++ ends)
  ++   story 4000 "Mcgr3x0" (know [isNetwork] ++ lack [indicatedSrtp] ++ on buildsModificationCommand [] [commandHas authorizedRulesIe "(S)RTP multiplexed media packet filter component"] ++ ends)
  ++   story 5000 "Mcgr4x0" (know [isNetwork, singleAccessIp, overWireline, l4sByPolicy] ++ on buildsModificationCommand [commandHas "ECN marking for L4S indication" ""] ++ ends)
  ++   story 6000 "Mcgr5x0" (know [isNetwork] ++ lack [singleAccessIp] ++ on buildsModificationCommand [] [commandHas "ECN marking for L4S indication" ""] ++ ends)
  ++   story 6100 "Mcgr5x1" (know [isNetwork] ++ lack [overWireline] ++ on buildsModificationCommand [] [commandHas "ECN marking for L4S indication" ""] ++ ends)
  ++   story 6200 "Mcgr5x2" (know [isNetwork] ++ lack [l4sByPolicy] ++ on buildsModificationCommand [] [commandHas "ECN marking for L4S indication" ""] ++ ends)

def mc7Subject : Subject where
  title := "5GSM: the network-requested modification command, part 7"
  members := [⟨retainsOnAlternativeSlice.watch⟩, ⟨givesN3qaiIe.watch⟩, ⟨maySignalSrtp.watch⟩, ⟨noSrtpOtherwise.watch⟩, ⟨mayGiveL4s.watch⟩, ⟨noL4sOtherwise.watch⟩]
  scenario := mc7Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
