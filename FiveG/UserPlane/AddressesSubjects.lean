import FiveG.UserPlane.Addresses

/-! The rules of `Addresses.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def addressesCourse1 : List Event := [
  planeSays 1 "upf" .answersResolutionItself [.proxyAskedForEthernetDnn, .resolutionRequestArrives] true,
  planeSays 2 "smf" .steersByDetection [.detectionFeature] true,
  planeSays 3 "smf" .steersByDetection [.reportingFeature] true,
  planeSays 4 "smf" .steersByDetection [.qosFeature] true,
  planeSays 5 "smf" .steersByDetection [.routingFeature] true,
  planeSays 6 "smf" .allocatesAnotherAddress [.singleAddressSession, .severalAnchorsByUlCl] false,
  planeSays 7 "ue" .requestsTheRuleType [.matchingRuleWithIpType, .typeInIpStack] true,
  planeSays 8 "ue" .requestsTheMatchAllType [.noSpecificRuleMatches, .matchAllRuleExists, .typeInIpStack] true,
  planeSays 9 "ue" .requestsIpv4v6 [.noSpecificRuleMatches, .noMatchAllRule, .stackBothVersions] true,
  planeSays 10 "ue" .requestsIpv4v6 [.noSpecificRuleMatches, .noMatchAllRule, .stackUnknown] true,
  planeSays 11 "ue" .requestsIpv4 [.noSpecificRuleMatches, .noMatchAllRule, .stackOnlyIpv4] true,
  planeSays 12 "ue" .requestsIpv6 [.noSpecificRuleMatches, .noMatchAllRule, .stackOnlyIpv6] true,
  planeSays 13 "smf" .listsRefusedTypes [.answeringTheUe] true,
  planeSays 14 "ue" .requestsARefusedType [.typeNamedNotAllowed] false,
  planeSays 15 "ue" .requestsTheOtherVersion [.needsOtherSingleVersion] true,
  planeSays 16 "smf" .managesAddressesByTheType [.typeSelected] true,
  planeSays 17 "smf" .allocatesAnIpv4Address [.ipv4Selected] true,
  planeSays 18 "smf" .allocatesAnIpv4Address [.ipv4v6Selected] true,
  planeSays 19 "smf" .allocatesAnIpv6Prefix [.ipv6Selected] true,
  planeSays 20 "smf" .allocatesAnIpv6Prefix [.ipv4v6Selected] true,
  planeSays 21 "smf" .handlesAddressMessages [.addressMessageFromUe] true,
  planeSays 22 "smf" .allocatesAnIpv6Prefix [.ipv4Selected] false,
  planeSays 23 "smf" .allocatesAnIpv4Address [.ipv6Selected] false,
  planeSays 24 "5gc" .allocatesPrefixByAutoconfiguration [.ipv6Supported] true,
  planeSays 25 "5gc" .configuresByStatelessDhcpv6 [.ipv6Supported] true,
  planeSays 26 "5gc" .delegatesByDhcpv6 [.ipv6Supported] true,
  planeSays 27 "ue" .asksIpv4InEstablishment [.sessionEstablishing] true,
  planeSays 28 "ue" .asksIpv4ByDhcpv4 [.sessionEstablishing] true
]

def addressesSubject1 : Subject where
  title := "23.501: UE IP addresses"
  members := [⟨upfShouldAnswerResolution.watch⟩, ⟨smfMaySteerByDetection.watch⟩, ⟨ulClKeepsOneAddress.watch⟩, ⟨ueRequestsTheType.watch⟩, ⟨smfMayListRefusedTypes.watch⟩, ⟨ueAvoidsRefusedTypes.watch⟩, ⟨ueMayAskTheOtherVersion.watch⟩, ⟨addressesFollowTheType.watch⟩, ⟨addressesStayInTheType.watch⟩, ⟨autoconfigurationIsSupported.watch⟩, ⟨dhcpv6MayBeSupported.watch⟩, ⟨ueMayChooseIpv4Way.watch⟩]
  scenario := addressesCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def addressesCourse2 : List Event := [
  planeSays 1 "network" .givesTheNullIpv4 [.ueAskedDhcpv4, .dhcpv4Allowed] true,
  planeSays 2 "ue" .acceptsTheGivenIpv4 [.ueAskedDhcpv4, .ipv4GivenInEstablishment] true,
  planeSays 3 "smf" .tellsThePcfTheIpv4 [.dynamicPolicy, .pcfNotToldAtEstablishment, .ipv4Allocated] true,
  planeSays 4 "smf" .tellsThePcfTheIpv4Release [.dynamicPolicy, .ipv4Released] true,
  planeSays 5 "smf" .servesDhcpToTheUe [.dhcpConfiguration] true,
  planeSays 6 "smf" .actsAsDhcpClient [.externalDhcp] true,
  planeSays 7 "5gc" .allocatesStaticAddress [.staticInSubscription] true,
  planeSays 8 "5gc" .allocatesStaticAddress [.staticConfigured] true,
  planeSays 9 "5gc" .provisionsStaticThroughNef [] true,
  planeSays 10 "5gc" .releasesForReestablishment [.staticAddressChanged] true,
  planeSays 11 "udm" .givesTheIpIndex [.ipSessionEstablishing] true,
  planeSays 12 "udm" .givesTheIpIndex [.fromThePcf, .pcfAddressNotYetKnown] true,
  planeSays 13 "pcf" .givesTheIpIndex [.fromThePcf, .pcfAddressKnown] false,
  planeSays 14 "smf" .appliesThePcfIndex [.indexFromBoth] true,
  planeSays 15 "smf" .choosesAllocationByIndex [.severalAllocationWays] true,
  planeSays 16 "smf" .allocatesFromAnchorPool [.noStaticAddress] true,
  planeSays 17 "smf" .takesAddressFromUpf [.noStaticAddress] true,
  planeSays 18 "smf" .takesAddressFromDn [.noStaticAddress] true,
  planeSays 19 "smf" .givesAPoolId [.addressFromDn] true,
  planeSays 20 "smf" .allocatesFromAnchorPool [] false,
  planeSays 21 "smf" .takesAddressFromUpf [] false,
  planeSays 22 "smf" .asksTheUpfOverN4 [.addressFromUpf] true,
  planeSays 23 "smf" .sendsAddressRequestsToDn [.addressFromDn] true,
  planeSays 24 "smf" .selectsUpfByAllocation [.configuredForUpfAddresses] true,
  planeSays 25 "smf" .allocatesItselfInstead [.configuredForUpfAddresses, .noFittingUpfAllocates, .configuredToAllocate] true,
  planeSays 26 "smf" .allocatesItselfInstead [.noFittingUpfAllocates, .notConfiguredToAllocate] false
]

def addressesSubject2 : Subject where
  title := "23.501: UE IP addresses (2)"
  members := [⟨networkMayGiveNullIpv4.watch⟩, ⟨ueShouldTakeGivenIpv4.watch⟩, ⟨smfServesDhcpAndInformsPcf.watch⟩, ⟨staticAddressesMayBeUsed.watch⟩, ⟨ipIndexMayBeGiven.watch⟩, ⟨pcfIndexOnlyWithoutAddress.watch⟩, ⟨pcfIndexWins.watch⟩, ⟨addressMayComeFromSeveralPlaces.watch⟩, ⟨allocationFromElsewhereNeedsNoStatic.watch⟩, ⟨smfFollowsTheAllocator.watch⟩, ⟨smfMayPickUpfByAllocation.watch⟩, ⟨smfAllocatesOnlyIfConfigured.watch⟩]
  scenario := addressesCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def addressesCourse3 : List Event := [
  planeSays 1 "upf" .givesDnsServerInformation [.allocatingAddress, .dnsInformationConfigured] true,
  planeSays 2 "upf" .translatesAddresses [] true,
  planeSays 3 "upf" .givesDnsServerInformation [.allocatingAddress, .noDnsInformationConfigured] false,
  planeSays 4 "ue" .solicitsAdvertisement [.statelessAutoconfiguration, .afterEstablishment] true,
  planeSays 5 "ue" .changesTheIdentifier [] true,
  planeSays 6 "ue" .checksReachability [] true,
  planeSays 7 "smf" .putsThePrefixInAdvertisements [.sendsAdvertisement] true,
  planeSays 8 "smf" .givesAnInterfaceIdentifier [.statelessAutoconfiguration, .firstPrefixOfSession] true,
  planeSays 9 "smf" .recordsSupiAndPrefix [.prefixAllocated] true,
  planeSays 10 "smf" .answersNeighborSolicitation [.solicitationFromUe] true,
  planeSays 11 "smf" .givesAnInterfaceIdentifier [.prefixForNewAnchor] false,
  planeSays 12 "ue" .usesTheGivenIdentifier [.identifierGiven] true,
  planeSays 13 "ue" .baseIdentifierOnUeIds [.buildsInterfaceIdentifier] false,
  planeSays 14 "smf" .assignsAShorterPrefix [] true,
  planeSays 15 "smf" .takesDelegationSpace [.delegationSpaceGiven] true,
  planeSays 16 "smf" .asksRapidCommit [.solicitsPrefixes] true,
  planeSays 17 "smf" .keepsSpaceAggregatable [.delegationSpaceGiven] true,
  planeSays 18 "smf" .excludesTheSessionPrefix [.ueSupportsExclusion, .delegatedHoldsSessionPrefix] true,
  planeSays 19 "smf" .asksPrefixExclusion [.solicitsPrefixes, .ueSupportsExclusion] true,
  planeSays 20 "smf" .followsRfc6603 [.exclusionUsed] true
]

def addressesSubject3 : Subject where
  title := "23.501: UE IP addresses (3)"
  members := [⟨upfMayGiveDnsAndNat.watch⟩, ⟨dnsInformationOnlyIfConfigured.watch⟩, ⟨ueMaySolicitAndProbe.watch⟩, ⟨smfAdvertisesThePrefix.watch⟩, ⟨noIdentifierForNewAnchor.watch⟩, ⟨ueUsesTheGivenIdentifier.watch⟩, ⟨ueAvoidsItsIdentities.watch⟩, ⟨shorterPrefixMayBeDelegated.watch⟩, ⟨delegationIsAggregatedAndExcluded.watch⟩]
  scenario := addressesCourse3
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
