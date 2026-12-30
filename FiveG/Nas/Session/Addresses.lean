import FiveG.Nas.Session.Vocabulary

/-! IP address allocation for a PDU session: by the SMF, in the UE, via NAS signalling, by IPv6 prefix delegation, for a 5G-RG or the W-AGF and for a ProSe relay (24.501 6.2.4). -/
namespace FiveG.Nas

def allocatesByVersionAndPolicyCases : List StepCase :=
  [([], [], [allocatesAccordingTo])]

/-- The SMF allocates the IP addresses of the UE from the selected IP versions and the operator policies. -/
abbrev allocatesByVersionAndPolicy : Rule (Step allocatesAddresses) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase allocatesByVersionAndPolicyCases
  demands x := x.done = true
  respected := { facts := [], deed := allocatesAccordingTo, done := true }
  broken := { facts := [], deed := allocatesAccordingTo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesByVersionAndPolicy.watch : Watch allocatesByVersionAndPolicy where read := fun es => onlyAbout (allocatesByVersionAndPolicyCases.flatMap (·.2.2)) (networkSteps allocatesAddresses .whole es)

def allocatesIpv4ForV4Cases : List StepCase :=
  [([sessionType "IPv4"], [], [allocatesIpv4]),
   ([sessionType "IPv4v6"], [], [allocatesIpv4])]

/-- An IPv4 PDU session, and an IPv4v6 one, get an IPv4 address. -/
abbrev allocatesIpv4ForV4 : Rule (Step allocatesAddresses) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase allocatesIpv4ForV4Cases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv4", true)], deed := allocatesIpv4, done := true }
  broken := { facts := [(sessionType "IPv4", true)], deed := allocatesIpv4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesIpv4ForV4.watch : Watch allocatesIpv4ForV4 where read := fun es => onlyAbout (allocatesIpv4ForV4Cases.flatMap (·.2.2)) (networkSteps allocatesAddresses .whole es)

def allocatesPrefixForV6Cases : List StepCase :=
  [([sessionType "IPv6"], [rgAllocation], [allocatesPrefix]),
   ([sessionType "IPv4v6"], [rgAllocation, relayAllocation], [allocatesPrefix])]

/-- An IPv6 PDU session gets an IPv6 prefix unless the SMF serves it as 6.2.4.3 says; an IPv4v6 one too, unless the SMF serves it as 6.2.4.3 or 6.2.4.4 says. -/
abbrev allocatesPrefixForV6 : Rule (Step allocatesAddresses) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase allocatesPrefixForV6Cases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv6", true), (rgAllocation, false)], deed := allocatesPrefix, done := true }
  broken := { facts := [(sessionType "IPv6", true), (rgAllocation, false)], deed := allocatesPrefix, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesPrefixForV6.watch : Watch allocatesPrefixForV6 where read := fun es => onlyAbout (allocatesPrefixForV6Cases.flatMap (·.2.2)) (networkSteps allocatesAddresses .whole es)

def allocatesLinkLocalIdCases : List StepCase :=
  [([sessionType "IPv6"], [], [allocatesIid]),
   ([sessionType "IPv4v6"], [], [allocatesIid])]

/-- An IPv6 or IPv4v6 PDU session gets an interface identifier for the IPv6 link local address. -/
abbrev allocatesLinkLocalId : Rule (Step allocatesAddresses) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase allocatesLinkLocalIdCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv6", true)], deed := allocatesIid, done := true }
  broken := { facts := [(sessionType "IPv6", true)], deed := allocatesIid, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesLinkLocalId.watch : Watch allocatesLinkLocalId where read := fun es => onlyAbout (allocatesLinkLocalIdCases.flatMap (·.2.2)) (networkSteps allocatesAddresses .whole es)

def allocatesSuggestedIdCases : List StepCase :=
  [([sessionType "IPv6", forFnRgByWagf, suggestedIid], [], [allocatesSuggested]),
   ([sessionType "IPv4v6", forFnRgByWagf, suggestedIid], [], [allocatesSuggested])]

/-- For an IPv6 or IPv4v6 PDU session that the W-AGF establishes for the FN-RG with a Suggested interface identifier IE, the SMF allocates this very interface identifier. -/
abbrev allocatesSuggestedId : Rule (Step allocatesAddresses) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase allocatesSuggestedIdCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv6", true), (forFnRgByWagf, true), (suggestedIid, true)], deed := allocatesSuggested, done := true }
  broken := { facts := [(sessionType "IPv6", true), (forFnRgByWagf, true), (suggestedIid, true)], deed := allocatesSuggested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesSuggestedId.watch : Watch allocatesSuggestedId where read := fun es => onlyAbout (allocatesSuggestedIdCases.flatMap (·.2.2)) (networkSteps allocatesAddresses .whole es)

def allocatesForGatewayCases : List StepCase :=
  [([sessionType "IPv6", rgAllocation], [], [allocatesForRg]),
   ([sessionType "IPv4v6", rgAllocation], [], [allocatesForRg])]

/-- For a 5G-RG, or the W-AGF on behalf of the FN-RG or the N5GC device, an IPv6 or IPv4v6 PDU session gets an IPv6 address, IPv6 prefixes, or both. -/
abbrev allocatesForGateway : Rule (Step allocatesAddresses) where
  sources := [⟨"24.501", "6.2.4.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase allocatesForGatewayCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv6", true), (rgAllocation, true)], deed := allocatesForRg, done := true }
  broken := { facts := [(sessionType "IPv6", true), (rgAllocation, true)], deed := allocatesForRg, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesForGateway.watch : Watch allocatesForGateway where read := fun es => onlyAbout (allocatesForGatewayCases.flatMap (·.2.2)) (networkSteps allocatesAddresses .whole es)

def obtainsIpv4AddressCases : List StepCase :=
  [([sessionType "IPv4"], [], [obtainsIpv4]),
   ([sessionType "IPv4v6"], [], [obtainsIpv4])]

/-- For an IPv4 or IPv4v6 PDU session, the UE gets its IPv4 address by NAS signalling as in 6.2.4.2, or by DHCPv4. -/
abbrev obtainsIpv4Address : Rule (Step sessionEstablished) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase obtainsIpv4AddressCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv4", true)], deed := obtainsIpv4, done := true }
  broken := { facts := [(sessionType "IPv4", true)], deed := obtainsIpv4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def obtainsIpv4Address.watch : Watch obtainsIpv4Address where read := fun es => onlyAbout (obtainsIpv4AddressCases.flatMap (·.2.2)) (ueSteps sessionEstablished .whole es)

def mayGetIpv4ConfigurationCases : List StepCase :=
  [([sessionType "IPv4"], [], [ipv4ConfigByDhcp, ipv4ConfigByNas]),
   ([sessionType "IPv4v6"], [], [ipv4ConfigByDhcp, ipv4ConfigByNas])]

/-- It may get its IPv4 configuration parameters, a DNS server address for one, by DHCPv4 or in the procedures of 6.4.1 and 6.3.2. -/
abbrev mayGetIpv4Configuration : Rule (Step sessionEstablished) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGetIpv4ConfigurationCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv4", true)], deed := ipv4ConfigByDhcp, done := true }
  broken := { facts := [(sessionType "IPv4", true)], deed := ipv4ConfigByDhcp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGetIpv4Configuration.watch : Watch mayGetIpv4Configuration where read := fun es => onlyAbout (mayGetIpv4ConfigurationCases.flatMap (·.2.2)) (ueSteps sessionEstablished .whole es)

def buildsIpv6LinkLocalCases : List StepCase :=
  [([sessionType "IPv6"], [], [buildsLinkLocal]),
   ([sessionType "IPv4v6"], [], [buildsLinkLocal])]

/-- For an IPv6 or IPv4v6 PDU session, the UE builds its IPv6 link local address from the interface identifier allocated. -/
abbrev buildsIpv6LinkLocal : Rule (Step sessionEstablished) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase buildsIpv6LinkLocalCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv6", true)], deed := buildsLinkLocal, done := true }
  broken := { facts := [(sessionType "IPv6", true)], deed := buildsLinkLocal, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def buildsIpv6LinkLocal.watch : Watch buildsIpv6LinkLocal where read := fun es => onlyAbout (buildsIpv6LinkLocalCases.flatMap (·.2.2)) (ueSteps sessionEstablished .whole es)

def prefixByAutoconfigurationCases : List StepCase :=
  [([sessionType "IPv6"], [rgOrWagf], [prefixBySlaac]),
   ([sessionType "IPv4v6"], [rgOrWagf], [prefixBySlaac])]

/-- It gets its /64 IPv6 prefix by stateless address autoconfiguration, except a 5G-RG or the W-AGF, which follow 6.2.4.3. -/
abbrev prefixByAutoconfiguration : Rule (Step sessionEstablished) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase prefixByAutoconfigurationCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv6", true), (rgOrWagf, false)], deed := prefixBySlaac, done := true }
  broken := { facts := [(sessionType "IPv6", true), (rgOrWagf, false)], deed := prefixBySlaac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixByAutoconfiguration.watch : Watch prefixByAutoconfiguration where read := fun es => onlyAbout (prefixByAutoconfigurationCases.flatMap (·.2.2)) (ueSteps sessionEstablished .whole es)

def mayGetIpv6ConfigurationCases : List StepCase :=
  [([sessionType "IPv6"], [rgOrWagf], [ipv6ConfigByDhcp]),
   ([sessionType "IPv4v6"], [rgOrWagf], [ipv6ConfigByDhcp]),
   ([sessionType "IPv6"], [], [ipv6ConfigByNas, dnsByRouterAdvertisement, performsDelegation]),
   ([sessionType "IPv4v6"], [], [ipv6ConfigByNas, dnsByRouterAdvertisement, performsDelegation])]

/-- It may get its IPv6 configuration parameters by stateless DHCPv6, except a 5G-RG or the W-AGF, or in the procedures of 6.4.1 and 6.3.2, or DNS server addresses in a Router Advertisement; and more IPv6 prefixes by the delegation of 6.2.4.2a. -/
abbrev mayGetIpv6Configuration : Rule (Step sessionEstablished) where
  sources := [⟨"24.501", "6.2.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGetIpv6ConfigurationCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv6", true), (rgOrWagf, false)], deed := ipv6ConfigByDhcp, done := true }
  broken := { facts := [(sessionType "IPv6", true), (rgOrWagf, false)], deed := ipv6ConfigByDhcp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGetIpv6Configuration.watch : Watch mayGetIpv6Configuration where read := fun es => onlyAbout (mayGetIpv6ConfigurationCases.flatMap (·.2.2)) (ueSteps sessionEstablished .whole es)

def sessionTypeFromStackCases : List StepCase :=
  [([buildsEstablishment, requestsIp, ipCapable "IPv4 and IPv6"], [ipUnknown], [typeByConfiguration]),
   ([buildsEstablishment, requestsIp, ipCapable "IPv6 only"], [ipUnknown], [setsSm sessionTypeField "IPv6"]),
   ([buildsEstablishment, requestsIp, ipCapable "IPv4 only"], [ipUnknown], [setsSm sessionTypeField "IPv4"]),
   ([buildsEstablishment, requestsIp, ipUnknown], [], [setsSm sessionTypeField "IPv4v6"])]

/-- A UE that requests IP connectivity sets the PDU session type from its IP stack: IPv4, IPv6 or IPv4v6 by configuration or policy if it can use both; IPv6 or IPv4 if it can use only that one; IPv4v6 if it does not know what its TE can use. -/
abbrev sessionTypeFromStack : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sessionTypeFromStackCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (requestsIp, true), (ipCapable "IPv4 and IPv6", true), (ipUnknown, false)], deed := typeByConfiguration, done := true }
  broken := { facts := [(buildsEstablishment, true), (requestsIp, true), (ipCapable "IPv4 and IPv6", true), (ipUnknown, false)], deed := typeByConfiguration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionTypeFromStack.watch : Watch sessionTypeFromStack where read := fun es => onlyAbout (sessionTypeFromStackCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def asksDhcpv4InEpcoCases : List StepCase :=
  [([buildsEstablishment, wantsDhcpv4], [], [indicatesDhcpv4])]

/-- A UE that wants DHCPv4 for its IPv4 address says so in the Extended protocol configuration options IE of the request. -/
abbrev asksDhcpv4InEpco : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksDhcpv4InEpcoCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (wantsDhcpv4, true)], deed := indicatesDhcpv4, done := true }
  broken := { facts := [(buildsEstablishment, true), (wantsDhcpv4, true)], deed := indicatesDhcpv4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksDhcpv4InEpco.watch : Watch asksDhcpv4InEpco where read := fun es => onlyAbout (asksDhcpv4InEpcoCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def weighsTypePolicyAndSubscriptionCases : List StepCase :=
  [([], [], [weighsRequest])]

/-- Allocating an IP address for the request, the network takes into account the PDU session type asked, its policies and the subscription. -/
abbrev weighsTypePolicyAndSubscription : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.2.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase weighsTypePolicyAndSubscriptionCases
  demands x := x.done = true
  respected := { facts := [], deed := weighsRequest, done := true }
  broken := { facts := [], deed := weighsRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def weighsTypePolicyAndSubscription.watch : Watch weighsTypePolicyAndSubscription where read := fun es => onlyAbout (weighsTypePolicyAndSubscriptionCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def addressOfSelectedTypeCases : List StepCase :=
  [([sessionType "IPv4"], [], [addressHasIpv4]),
   ([sessionType "IPv6"], [], [addressHasIid]),
   ([sessionType "IPv4v6"], [], [addressHasIpv4, addressHasIid])]

/-- The PDU address IE has an IPv4 address for a selected type IPv4, the interface identifier of the link local address for IPv6, both for IPv4v6. -/
abbrev addressOfSelectedType : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.2.4.2"⟩, ⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase addressOfSelectedTypeCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv4", true)], deed := addressHasIpv4, done := true }
  broken := { facts := [(sessionType "IPv4", true)], deed := addressHasIpv4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressOfSelectedType.watch : Watch addressOfSelectedType where read := fun es => onlyAbout (addressOfSelectedTypeCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def delegatesByDhcpv6Cases : List StepCase :=
  [([], [], [usesDhcpv6ForPrefixes, actsAsRequestingRouter, insertsIaPd])]

/-- For IPv6 prefix delegation, the UE requests the prefixes from the SMF with DHCPv6, as a Requesting Router, with identity associations for prefix delegation in a Solicit. A ProSe relay asking for prefixes does the same. -/
abbrev delegatesByDhcpv6 : Rule (Step delegatesPrefix) where
  sources := [⟨"24.501", "6.2.4.2a"⟩, ⟨"24.501", "6.2.4.4"⟩, ⟨"23.501", "5.8.2.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase delegatesByDhcpv6Cases
  demands x := x.done = true
  respected := { facts := [], deed := usesDhcpv6ForPrefixes, done := true }
  broken := { facts := [], deed := usesDhcpv6ForPrefixes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegatesByDhcpv6.watch : Watch delegatesByDhcpv6 where read := fun es => onlyAbout (delegatesByDhcpv6Cases.flatMap (·.2.2)) (ueSteps delegatesPrefix .whole es)

def delegationAfterPrefixCases : List StepCase :=
  [([slaacUsed], [prefixAllocated], [asksPrefixesEarly])]

/-- With stateless address autoconfiguration, the request for more prefixes waits for the PDU session establishment and the allocation of the IPv6 prefix. -/
abbrev delegationAfterPrefix : Rule (Step delegatesPrefix) where
  sources := [⟨"24.501", "6.2.4.2a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase delegationAfterPrefixCases
  demands x := x.done = false
  respected := { facts := [(slaacUsed, true), (prefixAllocated, false)], deed := asksPrefixesEarly, done := false }
  broken := { facts := [(slaacUsed, true), (prefixAllocated, false)], deed := asksPrefixesEarly, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegationAfterPrefix.watch : Watch delegationAfterPrefix where read := fun es => onlyAbout (delegationAfterPrefixCases.flatMap (·.2.2)) (ueSteps delegatesPrefix .whole es)

def mayAskRapidCommitCases : List StepCase :=
  [([], [], [includesRapidCommit])]

/-- The Solicit may have the Rapid Commit option. -/
abbrev mayAskRapidCommit : Rule (Step delegatesPrefix) where
  sources := [⟨"24.501", "6.2.4.2a"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskRapidCommitCases
  demands x := x.done = true
  respected := { facts := [], deed := includesRapidCommit, done := true }
  broken := { facts := [], deed := includesRapidCommit, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskRapidCommit.watch : Watch mayAskRapidCommit where read := fun es => onlyAbout (mayAskRapidCommitCases.flatMap (·.2.2)) (ueSteps delegatesPrefix .whole es)

def asksPdExcludeCases : List StepCase :=
  [([], [rgOrWagf], [includesPdExclude])]

/-- A UE other than a 5G-RG or the W-AGF asks for OPTION_PD_EXCLUDE in an OPTION_ORO of the DHCPv6 message. -/
abbrev asksPdExclude : Rule (Step delegatesPrefix) where
  sources := [⟨"24.501", "6.2.4.2a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksPdExcludeCases
  demands x := x.done = true
  respected := { facts := [(rgOrWagf, false)], deed := includesPdExclude, done := true }
  broken := { facts := [(rgOrWagf, false)], deed := includesPdExclude, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksPdExclude.watch : Watch asksPdExclude where read := fun es => onlyAbout (asksPdExcludeCases.flatMap (·.2.2)) (ueSteps delegatesPrefix .whole es)

def gatewayMayAskPdExcludeCases : List StepCase :=
  [([rgOrWagf], [], [includesPdExclude])]

/-- A 5G-RG or the W-AGF may ask for OPTION_PD_EXCLUDE. -/
abbrev gatewayMayAskPdExclude : Rule (Step delegatesPrefix) where
  sources := [⟨"24.501", "6.2.4.3"⟩]
  strength := .may
  actors := ["UE", "W-AGF"]
  applies x := x.inCase gatewayMayAskPdExcludeCases
  demands x := x.done = true
  respected := { facts := [(rgOrWagf, true)], deed := includesPdExclude, done := true }
  broken := { facts := [(rgOrWagf, true)], deed := includesPdExclude, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayMayAskPdExclude.watch : Watch gatewayMayAskPdExclude where read := fun es => onlyAbout (gatewayMayAskPdExcludeCases.flatMap (·.2.2)) (ueSteps delegatesPrefix .whole es)

def mayUseDelegatedPrefixesInS1Cases : List StepCase :=
  [([hasDelegatedPrefixes], [], [usesDelegatedPrefixes])]

/-- Prefixes delegated in a DHCPv6 Reply may be used after a change from N1 mode to S1 mode. -/
abbrev mayUseDelegatedPrefixesInS1 : Rule (Step changesToS1) where
  sources := [⟨"24.501", "6.2.4.2a"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUseDelegatedPrefixesInS1Cases
  demands x := x.done = true
  respected := { facts := [(hasDelegatedPrefixes, true)], deed := usesDelegatedPrefixes, done := true }
  broken := { facts := [(hasDelegatedPrefixes, true)], deed := usesDelegatedPrefixes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseDelegatedPrefixesInS1.watch : Watch mayUseDelegatedPrefixesInS1 where read := fun es => onlyAbout (mayUseDelegatedPrefixesInS1Cases.flatMap (·.2.2)) (ueSteps changesToS1 .whole es)

/-- They may be used after a change from S1 mode to N1 mode too. -/
abbrev mayUseDelegatedPrefixesInN1 : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.2.4.2a"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUseDelegatedPrefixesInS1Cases
  demands x := x.done = true
  respected := { facts := [(hasDelegatedPrefixes, true)], deed := usesDelegatedPrefixes, done := true }
  broken := { facts := [(hasDelegatedPrefixes, true)], deed := usesDelegatedPrefixes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseDelegatedPrefixesInN1.watch : Watch mayUseDelegatedPrefixesInN1 where read := fun es => onlyAbout (mayUseDelegatedPrefixesInS1Cases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def gatewayAutoconfiguresCases : List StepCase :=
  [([rgOrWagf], [managedFlag], [prefixBySlaac])]

/-- A 5G-RG, or the W-AGF, that gets a Router Advertisement whose Managed address configuration flag is zero gets its /64 prefix by stateless address autoconfiguration. -/
abbrev gatewayAutoconfigures : Rule (Step getsRouterAdvertisement) where
  sources := [⟨"24.501", "6.2.4.3"⟩]
  strength := .must
  actors := ["UE", "W-AGF"]
  applies x := x.inCase gatewayAutoconfiguresCases
  demands x := x.done = true
  respected := { facts := [(rgOrWagf, true), (managedFlag, false)], deed := prefixBySlaac, done := true }
  broken := { facts := [(rgOrWagf, true), (managedFlag, false)], deed := prefixBySlaac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayAutoconfigures.watch : Watch gatewayAutoconfigures where read := fun es => onlyAbout (gatewayAutoconfiguresCases.flatMap (·.2.2)) (ueSteps getsRouterAdvertisement .whole es)

def gatewayMayAskMoreWithoutFlagCases : List StepCase :=
  [([rgOrWagf], [managedFlag], [ipv6ConfigByDhcp, asksPrefixesByDhcpv6])]

/-- It may then get its IPv6 configuration parameters by stateless DHCPv6, and ask for more prefixes with DHCPv6. -/
abbrev gatewayMayAskMoreWithoutFlag : Rule (Step getsRouterAdvertisement) where
  sources := [⟨"24.501", "6.2.4.3"⟩]
  strength := .may
  actors := ["UE", "W-AGF"]
  applies x := x.inCase gatewayMayAskMoreWithoutFlagCases
  demands x := x.done = true
  respected := { facts := [(rgOrWagf, true), (managedFlag, false)], deed := ipv6ConfigByDhcp, done := true }
  broken := { facts := [(rgOrWagf, true), (managedFlag, false)], deed := ipv6ConfigByDhcp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayMayAskMoreWithoutFlag.watch : Watch gatewayMayAskMoreWithoutFlag where read := fun es => onlyAbout (gatewayMayAskMoreWithoutFlagCases.flatMap (·.2.2)) (ueSteps getsRouterAdvertisement .whole es)

def gatewayAddressByDhcpv6Cases : List StepCase :=
  [([rgOrWagf, managedFlag], [], [addressByDhcpv6])]

/-- With the flag set to one, it gets an IPv6 address by DHCPv6 with the identity association for non-temporary addresses. -/
abbrev gatewayAddressByDhcpv6 : Rule (Step getsRouterAdvertisement) where
  sources := [⟨"24.501", "6.2.4.3"⟩]
  strength := .must
  actors := ["UE", "W-AGF"]
  applies x := x.inCase gatewayAddressByDhcpv6Cases
  demands x := x.done = true
  respected := { facts := [(rgOrWagf, true), (managedFlag, true)], deed := addressByDhcpv6, done := true }
  broken := { facts := [(rgOrWagf, true), (managedFlag, true)], deed := addressByDhcpv6, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayAddressByDhcpv6.watch : Watch gatewayAddressByDhcpv6 where read := fun es => onlyAbout (gatewayAddressByDhcpv6Cases.flatMap (·.2.2)) (ueSteps getsRouterAdvertisement .whole es)

def gatewayMayAskMoreWithFlagCases : List StepCase :=
  [([rgOrWagf, managedFlag], [], [ipv6ConfigByDhcp, asksPrefixesByDhcpv6, bothIaOptions])]

/-- It may then get IPv6 configuration parameters and IPv6 prefixes by DHCPv6, asking for the prefix and the address in one message with IA_PD and IA_NA. -/
abbrev gatewayMayAskMoreWithFlag : Rule (Step getsRouterAdvertisement) where
  sources := [⟨"24.501", "6.2.4.3"⟩]
  strength := .may
  actors := ["UE", "W-AGF"]
  applies x := x.inCase gatewayMayAskMoreWithFlagCases
  demands x := x.done = true
  respected := { facts := [(rgOrWagf, true), (managedFlag, true)], deed := ipv6ConfigByDhcp, done := true }
  broken := { facts := [(rgOrWagf, true), (managedFlag, true)], deed := ipv6ConfigByDhcp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayMayAskMoreWithFlag.watch : Watch gatewayMayAskMoreWithFlag where read := fun es => onlyAbout (gatewayMayAskMoreWithFlagCases.flatMap (·.2.2)) (ueSteps getsRouterAdvertisement .whole es)

def gatewayDelegatesAsInPrefixDelegationCases : List StepCase :=
  [([rgOrWagf, requestsPrefixes], [], [actsAsRequestingRouter, performsDelegation])]

/-- A 5G-RG or the W-AGF that asks for prefixes with DHCPv6 is a Requesting Router and follows 6.2.4.2a, whatever the flag. -/
abbrev gatewayDelegatesAsInPrefixDelegation : Rule (Step getsRouterAdvertisement) where
  sources := [⟨"24.501", "6.2.4.3"⟩]
  strength := .must
  actors := ["UE", "W-AGF"]
  applies x := x.inCase gatewayDelegatesAsInPrefixDelegationCases
  demands x := x.done = true
  respected := { facts := [(rgOrWagf, true), (requestsPrefixes, true)], deed := actsAsRequestingRouter, done := true }
  broken := { facts := [(rgOrWagf, true), (requestsPrefixes, true)], deed := actsAsRequestingRouter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayDelegatesAsInPrefixDelegation.watch : Watch gatewayDelegatesAsInPrefixDelegation where read := fun es => onlyAbout (gatewayDelegatesAsInPrefixDelegationCases.flatMap (·.2.2)) (ueSteps getsRouterAdvertisement .whole es)

def gatewayMayGetAcsCases : List StepCase :=
  [([is5gRg], [], [acsByDhcp])]

/-- A 5G-RG may get ACS information by DHCP, as BBF TR-069 or TR-369 say. -/
abbrev gatewayMayGetAcs : Rule (Step sessionEstablished) where
  sources := [⟨"24.501", "6.2.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase gatewayMayGetAcsCases
  demands x := x.done = true
  respected := { facts := [(is5gRg, true)], deed := acsByDhcp, done := true }
  broken := { facts := [(is5gRg, true)], deed := acsByDhcp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayMayGetAcs.watch : Watch gatewayMayGetAcs where read := fun es => onlyAbout (gatewayMayGetAcsCases.flatMap (·.2.2)) (ueSteps sessionEstablished .whole es)

def relayCanDelegateCases : List StepCase :=
  [([relayUe], [], [supportsRequestingRouter])]

/-- A ProSe layer-3 relay that needs to indicate an IPv6 Router in the IP address configuration IE of 24.554 supports being a Requesting Router, to ask the SMF for prefixes beyond its /64 one. -/
abbrev relayCanDelegate : Rule (Step indicatesIpv6Router) where
  sources := [⟨"24.501", "6.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayCanDelegateCases
  demands x := x.done = true
  respected := { facts := [(relayUe, true)], deed := supportsRequestingRouter, done := true }
  broken := { facts := [(relayUe, true)], deed := supportsRequestingRouter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayCanDelegate.watch : Watch relayCanDelegate where read := fun es => onlyAbout (relayCanDelegateCases.flatMap (·.2.2)) (ueSteps indicatesIpv6Router .whole es)

end FiveG.Nas
