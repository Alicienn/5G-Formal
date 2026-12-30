import FiveG.Nas.Session.Addresses
import FiveG.Nas.Subjects

/-! The subjects of iP address allocation for a PDU session: by the SMF, in the UE, via NAS signalling, by IPv6 prefix delegation, for a 5G-RG or the W-AGF and for a ProSe relay (24.501 6.2.4). -/
namespace FiveG.Nas

def smAddresses1aScenario : List Event :=
  story 1000 "A0ar0x0" (know [isNetwork] ++ on allocatesAddresses [allocatesAccordingTo] ++ ends)
  ++   story 2000 "A0ar1x0" (know [isNetwork, sessionType "IPv4"] ++ on allocatesAddresses [allocatesIpv4] ++ ends)
  ++   story 2100 "A0ar1x1" (know [isNetwork, sessionType "IPv4v6"] ++ on allocatesAddresses [allocatesIpv4] ++ ends)
  ++   story 3000 "A0ar2x0" (know [isNetwork, sessionType "IPv6"] ++ lack [rgAllocation] ++ on allocatesAddresses [allocatesPrefix] ++ ends)
  ++   story 3100 "A0ar2x1" (know [isNetwork, sessionType "IPv4v6"] ++ lack [rgAllocation, relayAllocation] ++ on allocatesAddresses [allocatesPrefix] ++ ends)
  ++   story 4000 "A0ar3x0" (know [isNetwork, sessionType "IPv6"] ++ on allocatesAddresses [allocatesIid] ++ ends)
  ++   story 4100 "A0ar3x1" (know [isNetwork, sessionType "IPv4v6"] ++ on allocatesAddresses [allocatesIid] ++ ends)
  ++   story 5000 "A0ar4x0" (know [isNetwork, sessionType "IPv6", forFnRgByWagf, suggestedIid] ++ on allocatesAddresses [allocatesSuggested] ++ ends)
  ++   story 5100 "A0ar4x1" (know [isNetwork, sessionType "IPv4v6", forFnRgByWagf, suggestedIid] ++ on allocatesAddresses [allocatesSuggested] ++ ends)
  ++   story 6000 "A0ar5x0" (know [isNetwork, sessionType "IPv6", rgAllocation] ++ on allocatesAddresses [allocatesForRg] ++ ends)
  ++   story 6100 "A0ar5x1" (know [isNetwork, sessionType "IPv4v6", rgAllocation] ++ on allocatesAddresses [allocatesForRg] ++ ends)
  ++   story 7000 "A0ar6x0" (know [isUe, sessionType "IPv4"] ++ on sessionEstablished [obtainsIpv4] ++ ends)
  ++   story 7100 "A0ar6x1" (know [isUe, sessionType "IPv4v6"] ++ on sessionEstablished [obtainsIpv4] ++ ends)
  ++   story 8000 "A0ar7x0" (know [isUe, sessionType "IPv4"] ++ on sessionEstablished [ipv4ConfigByDhcp, ipv4ConfigByNas] ++ ends)
  ++   story 8100 "A0ar7x1" (know [isUe, sessionType "IPv4v6"] ++ on sessionEstablished [ipv4ConfigByDhcp, ipv4ConfigByNas] ++ ends)
  ++   story 9000 "A0ar8x0" (know [isUe, sessionType "IPv6"] ++ on sessionEstablished [buildsLinkLocal] ++ ends)
  ++   story 9100 "A0ar8x1" (know [isUe, sessionType "IPv4v6"] ++ on sessionEstablished [buildsLinkLocal] ++ ends)
  ++   story 10000 "A0ar9x0" (know [isUe, sessionType "IPv6"] ++ lack [rgOrWagf] ++ on sessionEstablished [prefixBySlaac] ++ ends)
  ++   story 10100 "A0ar9x1" (know [isUe, sessionType "IPv4v6"] ++ lack [rgOrWagf] ++ on sessionEstablished [prefixBySlaac] ++ ends)

def smAddresses1aSubject : Subject where
  title := "5GSM: IP address allocation, part 1"
  members := [⟨allocatesByVersionAndPolicy.watch⟩, ⟨allocatesIpv4ForV4.watch⟩, ⟨allocatesPrefixForV6.watch⟩, ⟨allocatesLinkLocalId.watch⟩, ⟨allocatesSuggestedId.watch⟩, ⟨allocatesForGateway.watch⟩, ⟨obtainsIpv4Address.watch⟩, ⟨mayGetIpv4Configuration.watch⟩, ⟨buildsIpv6LinkLocal.watch⟩, ⟨prefixByAutoconfiguration.watch⟩]
  scenario := smAddresses1aScenario
  together := Or.inr (by decide +kernel)

def smAddresses1bScenario : List Event :=
  story 1000 "A0br0x0" (know [isUe, sessionType "IPv6"] ++ lack [rgOrWagf] ++ on sessionEstablished [ipv6ConfigByDhcp] ++ ends)
  ++   story 1100 "A0br0x1" (know [isUe, sessionType "IPv4v6"] ++ lack [rgOrWagf] ++ on sessionEstablished [ipv6ConfigByDhcp] ++ ends)
  ++   story 1200 "A0br0x2" (know [isUe, sessionType "IPv6"] ++ on sessionEstablished [ipv6ConfigByNas, dnsByRouterAdvertisement, performsDelegation] ++ ends)
  ++   story 1300 "A0br0x3" (know [isUe, sessionType "IPv4v6"] ++ on sessionEstablished [ipv6ConfigByNas, dnsByRouterAdvertisement, performsDelegation] ++ ends)
  ++   story 2000 "A0br1x0" (know [isUe, buildsEstablishment, requestsIp, ipCapable "IPv4 and IPv6"] ++ lack [ipUnknown] ++ on buildsSmRequest [typeByConfiguration] ++ ends)
  ++   story 2100 "A0br1x1" (know [isUe, buildsEstablishment, requestsIp, ipCapable "IPv6 only"] ++ lack [ipUnknown] ++ on buildsSmRequest [setsSm sessionTypeField "IPv6"] ++ ends)
  ++   story 2200 "A0br1x2" (know [isUe, buildsEstablishment, requestsIp, ipCapable "IPv4 only"] ++ lack [ipUnknown] ++ on buildsSmRequest [setsSm sessionTypeField "IPv4"] ++ ends)
  ++   story 2300 "A0br1x3" (know [isUe, buildsEstablishment, requestsIp, ipUnknown] ++ on buildsSmRequest [setsSm sessionTypeField "IPv4v6"] ++ ends)
  ++   story 3000 "A0br2x0" (know [isUe, buildsEstablishment, wantsDhcpv4] ++ on buildsSmRequest [indicatesDhcpv4] ++ ends)
  ++   story 4000 "A0br3x0" (know [isNetwork] ++ on getsEstablishmentRequest [weighsRequest] ++ ends)
  ++   story 5000 "A0br4x0" (know [isNetwork, sessionType "IPv4"] ++ on getsEstablishmentRequest [addressHasIpv4] ++ ends)
  ++   story 5100 "A0br4x1" (know [isNetwork, sessionType "IPv6"] ++ on getsEstablishmentRequest [addressHasIid] ++ ends)
  ++   story 5200 "A0br4x2" (know [isNetwork, sessionType "IPv4v6"] ++ on getsEstablishmentRequest [addressHasIpv4, addressHasIid] ++ ends)
  ++   story 6000 "A0br5x0" (know [isUe] ++ on delegatesPrefix [usesDhcpv6ForPrefixes, actsAsRequestingRouter, insertsIaPd] ++ ends)
  ++   story 7000 "A0br6x0" (know [isUe, slaacUsed] ++ lack [prefixAllocated] ++ on delegatesPrefix [] [asksPrefixesEarly] ++ ends)
  ++   story 8000 "A0br7x0" (know [isUe] ++ on delegatesPrefix [includesRapidCommit] ++ ends)
  ++   story 9000 "A0br8x0" (know [isUe] ++ lack [rgOrWagf] ++ on delegatesPrefix [includesPdExclude] ++ ends)
  ++   story 10000 "A0br9x0" (know [isUe, rgOrWagf] ++ on delegatesPrefix [includesPdExclude] ++ ends)

def smAddresses1bSubject : Subject where
  title := "5GSM: IP address allocation, part 2"
  members := [⟨mayGetIpv6Configuration.watch⟩, ⟨sessionTypeFromStack.watch⟩, ⟨asksDhcpv4InEpco.watch⟩, ⟨weighsTypePolicyAndSubscription.watch⟩, ⟨addressOfSelectedType.watch⟩, ⟨delegatesByDhcpv6.watch⟩, ⟨delegationAfterPrefix.watch⟩, ⟨mayAskRapidCommit.watch⟩, ⟨asksPdExclude.watch⟩, ⟨gatewayMayAskPdExclude.watch⟩]
  scenario := smAddresses1bScenario
  together := Or.inr (by decide +kernel)

def smAddresses1cScenario : List Event :=
  story 1000 "A0cr0x0" (know [isUe, hasDelegatedPrefixes] ++ on changesToS1 [usesDelegatedPrefixes] ++ ends)
  ++   story 2000 "A0cr1x0" (know [isUe, hasDelegatedPrefixes] ++ on changesToN1 [usesDelegatedPrefixes] ++ ends)
  ++   story 3000 "A0cr2x0" (know [isUe, rgOrWagf] ++ lack [managedFlag] ++ on getsRouterAdvertisement [prefixBySlaac] ++ ends)
  ++   story 4000 "A0cr3x0" (know [isUe, rgOrWagf] ++ lack [managedFlag] ++ on getsRouterAdvertisement [ipv6ConfigByDhcp, asksPrefixesByDhcpv6] ++ ends)
  ++   story 5000 "A0cr4x0" (know [isUe, rgOrWagf, managedFlag] ++ on getsRouterAdvertisement [addressByDhcpv6] ++ ends)
  ++   story 6000 "A0cr5x0" (know [isUe, rgOrWagf, managedFlag] ++ on getsRouterAdvertisement [ipv6ConfigByDhcp, asksPrefixesByDhcpv6, bothIaOptions] ++ ends)
  ++   story 7000 "A0cr6x0" (know [isUe, rgOrWagf, requestsPrefixes] ++ on getsRouterAdvertisement [actsAsRequestingRouter, performsDelegation] ++ ends)
  ++   story 8000 "A0cr7x0" (know [isUe, is5gRg] ++ on sessionEstablished [acsByDhcp] ++ ends)
  ++   story 9000 "A0cr8x0" (know [isUe, relayUe] ++ on indicatesIpv6Router [supportsRequestingRouter] ++ ends)

def smAddresses1cSubject : Subject where
  title := "5GSM: IP address allocation, part 3"
  members := [⟨mayUseDelegatedPrefixesInS1.watch⟩, ⟨mayUseDelegatedPrefixesInN1.watch⟩, ⟨gatewayAutoconfigures.watch⟩, ⟨gatewayMayAskMoreWithoutFlag.watch⟩, ⟨gatewayAddressByDhcpv6.watch⟩, ⟨gatewayMayAskMoreWithFlag.watch⟩, ⟨gatewayDelegatesAsInPrefixDelegation.watch⟩, ⟨gatewayMayGetAcs.watch⟩, ⟨relayCanDelegate.watch⟩]
  scenario := smAddresses1cScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
