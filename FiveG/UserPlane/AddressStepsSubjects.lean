import FiveG.UserPlane.AddressSteps

/-! The rules of `AddressSteps.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def addressStepsCourse1 : List Event := [
  planeWrites 1 "ue" .typeRequest [.matchingRuleWithIpType, .typeInIpStack] [(.typeOfRule, [11])] [(.sessionType, [11])] true,
  planeWrites 2 "ue" .typeRequest [.noSpecificRuleMatches, .matchAllRuleExists, .typeInIpStack] [(.typeOfRule, [11])] [(.sessionType, [11])] true,
  planeWrites 3 "ue" .typeRequest [.noSpecificRuleMatches, .noMatchAllRule, .stackBothVersions] [] [(.sessionType, [3])] true,
  planeWrites 4 "ue" .typeRequest [.noSpecificRuleMatches, .noMatchAllRule, .stackUnknown] [] [(.sessionType, [3])] true,
  planeWrites 5 "ue" .typeRequest [.noSpecificRuleMatches, .noMatchAllRule, .stackOnlyIpv4] [] [(.sessionType, [1])] true,
  planeWrites 6 "ue" .typeRequest [.noSpecificRuleMatches, .noMatchAllRule, .stackOnlyIpv6] [] [(.sessionType, [2])] true,
  planeWrites 7 "smf" .typeChoice [.asksOneVersion, .dnnSupportsIt] [(.typeOfUe, [11])] [(.sessionType, [11])] true,
  planeWrites 8 "smf" .typeChoice [.asksBothVersions] [] [(.sessionType, [3])] true,
  planeWrites 9 "v-smf" .createRequestToHome [.homeRoutedSession] [(.typeOfUe, [11])] [(.sessionType, [11])] true,
  planeWrites 10 "v-smf" .acceptToUe [.homeRoutedSession] [(.typeOfHome, [11])] [(.sessionType, [11])] true,
  planeWrites 11 "smf" .acceptToUe [.ipv4Allocated] [(.allocatedIpv4, [19])] [(.ipv4Address, [19])] true,
  planeSays 12 "network" .givesUsableIpv4 [.ueAskedDhcpv4, .dhcpv4Allowed] false,
  planeSays 13 "ue" .startsDhcpv4 [.ueAskedDhcpv4, .noUsableIpv4, .afterEstablishment] true,
  planeSays 14 "smf" .choosesDhcpByDnnConfiguration [.noAllocationRequest] true,
  planeSays 15 "smf" .asksAnchorToForwardDhcp [.dhcpConfiguration] true,
  planeSays 16 "smf" .asksN6UpfToForwardDhcp [.externalDhcp] true,
  planeSays 17 "upf" .playsADhcpPart [.dhcpConfiguration] false,
  planeSays 18 "upf" .playsADhcpPart [.externalDhcp] false,
  planeSays 19 "smf" .retrievesStaticFromUdm [.ipSessionEstablishing, .staticInSubscription] true,
  planeSays 20 "smf" .retrievesStaticFromServer [.ipSessionEstablishing, .staticNotInSubscription, .staticInServer] true,
  planeWrites 21 "smf" .addressAllocation [.ipSessionEstablishing, .staticInSubscription] [(.staticAddress, [23])] [(.address, [23])] true,
  planeWrites 22 "smf" .addressAllocation [.ipSessionEstablishing, .staticNotInSubscription, .staticInServer] [(.serverAddress, [23])] [(.address, [23])] true,
  planeWrites 23 "smf" .allocationChoice [.indexFromBoth] [(.pcfIndex, [29])] [(.ipIndex, [29])] true,
  planeSays 24 "smf" .allocatesFromForeignPool [.poolOfAnother] false
]

def addressStepsSubject1 : Subject where
  title := "23.501: how an address comes to the UE"
  members := [⟨ueRequestsTheType.watch⟩, ⟨smfSelectsTheType.watch⟩, ⟨visitedSmfPassesTheTypes.watch⟩, ⟨ipv4GoesInTheAcceptance.watch⟩, ⟨dhcpv4TakesTheAddressOut.watch⟩, ⟨ueStartsDhcpv4.watch⟩, ⟨smfArrangesDhcp.watch⟩, ⟨upfOnlyForwardsDhcp.watch⟩, ⟨staticAddressIsRetrieved.watch⟩, ⟨staticAddressIsTheOneStored.watch⟩, ⟨pcfIndexWins.watch⟩, ⟨poolHasOneOwner.watch⟩]
  scenario := addressStepsCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def addressStepsCourse2 : List Event := [
  planeSays 1 "smf" .learnsUpfSupport [.configuredForUpfAddresses] true,
  planeSays 2 "smf" .learnsUpfSupport [.l2tpWanted] true,
  planeSays 3 "smf" .releasesTheAddress [.sessionReleased] true,
  planeSays 4 "ue" .choosesSourceByRoutingRules [.multiHomedSession] true,
  planeSays 5 "ue" .prefersPreconfiguredRule [.multiHomedSession, .bothRulesApply] false,
  planeSays 6 "smf" .generatesRoutingRules [.multiHomedSession] true,
  planeSays 7 "smf" .sendsRoutingRules [.multiHomedSession] true,
  planeSays 8 "smf" .generatesRulesFromSdfTemplates [.dynamicPolicy, .makingRoutingRules] true,
  planeSays 9 "smf" .sendsRulesThroughTheUpf [.sendingRoutingRules] true,
  planeWrites 10 "smf" .routerAdvertisement [.statelessAutoconfiguration] [(.allocatedPrefix, [33]), (.otherPrefixes, [5037])] [(.ipv6Prefix, [33])] true,
  planeWrites 11 "ue" .fullAddress [.statelessAutoconfiguration, .advertisementReceived] [(.advertisedPrefix, [33])] [(.ipv6Prefix, [33])] true,
  planeWrites 12 "smf" .identifierForUe [.statelessAutoconfiguration, .firstPrefixOfSession] [(.networkInterfaceIds, [5045])] [(.interfaceId, [41])] true,
  planeWrites 13 "ue" .linkLocalAddress [.identifierGiven] [(.givenInterfaceId, [41])] [(.interfaceId, [41])] true,
  planeWrites 14 "smf" .prefixRecord [.prefixAllocated] [(.supiOfUe, [47]), (.allocatedPrefix, [33])] [(.supi, [47]), (.ipv6Prefix, [33])] true,
  planeSays 15 "smf" .sendsIpv6MessagesOverUpf [.ipv6MessageExchanged] true,
  planeSays 16 "smf" .sendsIpv6MessagesOverAmf [.ipv6MessageExchanged, .controlPlaneCiot, .afterEstablishment] true
]

def addressStepsSubject2 : Subject where
  title := "23.501: how an address comes to the UE (2)"
  members := [⟨smfLearnsWhatTheUpfSupports.watch⟩, ⟨addressIsReleasedWithTheSession.watch⟩, ⟨sourcePrefixFollowsTheRules.watch⟩, ⟨receivedRulesComeFirst.watch⟩, ⟨smfMayMakeRoutingRules.watch⟩, ⟨routingRulesFollowThePccRules.watch⟩, ⟨advertisedPrefixIsTheUes.watch⟩, ⟨ueBuildsItsAddress.watch⟩, ⟨linkLocalAddressesDiffer.watch⟩, ⟨ueUsesTheGivenIdentifier.watch⟩, ⟨prefixIsRecordedWithItsUe.watch⟩, ⟨ipv6MessagesHaveTheirPath.watch⟩]
  scenario := addressStepsCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def addressStepsCourse3 : List Event := [
  planeSays 1 "smf" .takesDefaultFromTheShorter [.shorterPrefixAssigned] true,
  planeSays 2 "smf" .servesPrefixDelegation [.solicitReceived] true,
  planeWrites 3 "smf" .delegatedSpace [.delegating] [(.allocatedPrefix, [5035])] [(.delegatedPrefixes, [51])] true,
  planeSays 4 "ue" .solicitsMorePrefixes [.autoconfigurationNotDone] false,
  planeWrites 5 "smf" .dhcpv6Reply [.solicitReceived] [(.iaPdSent, [53, 1053])] [(.iaPdAnswered, [53, 1053])] true
]

def addressStepsSubject3 : Subject where
  title := "23.501: how an address comes to the UE (3)"
  members := [⟨prefixDelegationRunsSo.watch⟩, ⟨delegatedPrefixesAreOthers.watch⟩, ⟨delegationWaitsForAutoconfiguration.watch⟩, ⟨eachIaPdIsAnswered.watch⟩]
  scenario := addressStepsCourse3
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
