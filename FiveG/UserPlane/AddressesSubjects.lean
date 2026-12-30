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
  planeSays 7 "smf" .listsRefusedTypes [.answeringTheUe] true,
  planeSays 8 "ue" .requestsARefusedType [.typeNamedNotAllowed] false,
  planeSays 9 "ue" .requestsTheOtherVersion [.needsOtherSingleVersion] true,
  planeSays 10 "smf" .managesAddressesByTheType [.typeSelected] true,
  planeSays 11 "smf" .allocatesAnIpv4Address [.ipv4Selected] true,
  planeSays 12 "smf" .allocatesAnIpv4Address [.ipv4v6Selected] true,
  planeSays 13 "smf" .allocatesAnIpv6Prefix [.ipv6Selected] true,
  planeSays 14 "smf" .allocatesAnIpv6Prefix [.ipv4v6Selected] true,
  planeSays 15 "smf" .handlesAddressMessages [.addressMessageFromUe] true,
  planeSays 16 "smf" .allocatesAnIpv6Prefix [.ipv4Selected] false,
  planeSays 17 "smf" .allocatesAnIpv4Address [.ipv6Selected] false,
  planeSays 18 "5gc" .allocatesPrefixByAutoconfiguration [.ipv6Supported] true,
  planeSays 19 "5gc" .configuresByStatelessDhcpv6 [.ipv6Supported] true,
  planeSays 20 "5gc" .delegatesByDhcpv6 [.ipv6Supported] true,
  planeSays 21 "ue" .asksIpv4InEstablishment [.sessionEstablishing] true,
  planeSays 22 "ue" .asksIpv4ByDhcpv4 [.sessionEstablishing] true,
  planeSays 23 "network" .givesTheNullIpv4 [.ueAskedDhcpv4, .dhcpv4Allowed] true
]

def addressesSubject1 : Subject where
  title := "23.501: UE IP addresses"
  members := [⟨upfShouldAnswerResolution.watch⟩, ⟨smfMaySteerByDetection.watch⟩, ⟨ulClKeepsOneAddress.watch⟩, ⟨smfMayListRefusedTypes.watch⟩, ⟨ueAvoidsRefusedTypes.watch⟩, ⟨ueMayAskTheOtherVersion.watch⟩, ⟨addressesFollowTheType.watch⟩, ⟨addressesStayInTheType.watch⟩, ⟨autoconfigurationIsSupported.watch⟩, ⟨dhcpv6MayBeSupported.watch⟩, ⟨ueMayChooseIpv4Way.watch⟩, ⟨networkMayGiveNullIpv4.watch⟩]
  scenario := addressesCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def addressesCourse2 : List Event := [
  planeSays 1 "ue" .acceptsTheGivenIpv4 [.ueAskedDhcpv4, .ipv4GivenInEstablishment] true,
  planeSays 2 "smf" .tellsThePcfTheIpv4 [.dynamicPolicy, .pcfNotToldAtEstablishment, .ipv4Allocated] true,
  planeSays 3 "smf" .tellsThePcfTheIpv4Release [.dynamicPolicy, .ipv4Released] true,
  planeSays 4 "smf" .servesDhcpToTheUe [.dhcpConfiguration] true,
  planeSays 5 "smf" .actsAsDhcpClient [.externalDhcp] true,
  planeSays 6 "5gc" .allocatesStaticAddress [.staticInSubscription] true,
  planeSays 7 "5gc" .allocatesStaticAddress [.staticConfigured] true,
  planeSays 8 "5gc" .provisionsStaticThroughNef [] true,
  planeSays 9 "5gc" .releasesForReestablishment [.staticAddressChanged] true,
  planeSays 10 "udm" .givesTheIpIndex [.ipSessionEstablishing] true,
  planeSays 11 "udm" .givesTheIpIndex [.fromThePcf, .pcfAddressNotYetKnown] true,
  planeSays 12 "pcf" .givesTheIpIndex [.fromThePcf, .pcfAddressKnown] false,
  planeSays 13 "smf" .choosesAllocationByIndex [.severalAllocationWays] true,
  planeSays 14 "smf" .allocatesFromAnchorPool [.noStaticAddress] true,
  planeSays 15 "smf" .takesAddressFromUpf [.noStaticAddress] true,
  planeSays 16 "smf" .takesAddressFromDn [.noStaticAddress] true,
  planeSays 17 "smf" .givesAPoolId [.addressFromDn] true,
  planeSays 18 "smf" .allocatesFromAnchorPool [] false,
  planeSays 19 "smf" .takesAddressFromUpf [] false,
  planeSays 20 "smf" .asksTheUpfOverN4 [.addressFromUpf] true,
  planeSays 21 "smf" .sendsAddressRequestsToDn [.addressFromDn] true,
  planeSays 22 "smf" .selectsUpfByAllocation [.configuredForUpfAddresses] true,
  planeSays 23 "smf" .allocatesItselfInstead [.configuredForUpfAddresses, .noFittingUpfAllocates, .configuredToAllocate] true,
  planeSays 24 "smf" .allocatesItselfInstead [.noFittingUpfAllocates, .notConfiguredToAllocate] false,
  planeSays 25 "upf" .givesDnsServerInformation [.allocatingAddress, .dnsInformationConfigured] true,
  planeSays 26 "upf" .translatesAddresses [] true,
  planeSays 27 "upf" .givesDnsServerInformation [.allocatingAddress, .noDnsInformationConfigured] false
]

def addressesSubject2 : Subject where
  title := "23.501: UE IP addresses (2)"
  members := [⟨ueShouldTakeGivenIpv4.watch⟩, ⟨smfServesDhcpAndInformsPcf.watch⟩, ⟨staticAddressesMayBeUsed.watch⟩, ⟨ipIndexMayBeGiven.watch⟩, ⟨pcfIndexOnlyWithoutAddress.watch⟩, ⟨addressMayComeFromSeveralPlaces.watch⟩, ⟨allocationFromElsewhereNeedsNoStatic.watch⟩, ⟨smfFollowsTheAllocator.watch⟩, ⟨smfMayPickUpfByAllocation.watch⟩, ⟨smfAllocatesOnlyIfConfigured.watch⟩, ⟨upfMayGiveDnsAndNat.watch⟩, ⟨dnsInformationOnlyIfConfigured.watch⟩]
  scenario := addressesCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def addressesCourse3 : List Event := [
  planeSays 1 "ue" .solicitsAdvertisement [.statelessAutoconfiguration, .afterEstablishment] true,
  planeSays 2 "ue" .changesTheIdentifier [] true,
  planeSays 3 "ue" .checksReachability [] true,
  planeSays 4 "ue" .choosesOtherIdentifier [.statelessAutoconfiguration] true,
  planeSays 5 "smf" .sendsTheAdvertisement [.statelessAutoconfiguration, .afterEstablishment] true,
  planeSays 6 "smf" .givesAnInterfaceIdentifier [.statelessAutoconfiguration, .firstPrefixOfSession] true,
  planeSays 7 "smf" .answersNeighborSolicitation [.solicitationFromUe] true,
  planeSays 8 "smf" .givesAnInterfaceIdentifier [.prefixForNewAnchor] false,
  planeSays 9 "ue" .baseIdentifierOnUeIds [.buildsInterfaceIdentifier] false,
  planeSays 10 "smf" .assignsAShorterPrefix [] true,
  planeSays 11 "smf" .takesDelegationSpace [.delegationSpaceGiven] true,
  planeSays 12 "smf" .asksRapidCommit [.solicitsPrefixes] true,
  planeSays 13 "smf" .keepsSpaceAggregatable [.delegationSpaceGiven] true,
  planeSays 14 "smf" .excludesTheSessionPrefix [.ueSupportsExclusion, .delegatedHoldsSessionPrefix] true,
  planeSays 15 "smf" .asksPrefixExclusion [.solicitsPrefixes, .ueSupportsExclusion] true,
  planeSays 16 "smf" .followsRfc6603 [.exclusionUsed] true
]

def addressesSubject3 : Subject where
  title := "23.501: UE IP addresses (3)"
  members := [⟨ueMaySolicitAndProbe.watch⟩, ⟨smfAdvertisesThePrefix.watch⟩, ⟨noIdentifierForNewAnchor.watch⟩, ⟨ueAvoidsItsIdentities.watch⟩, ⟨shorterPrefixMayBeDelegated.watch⟩, ⟨delegationIsAggregatedAndExcluded.watch⟩]
  scenario := addressesCourse3
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
