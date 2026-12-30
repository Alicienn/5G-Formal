import FiveG.UserPlane.PlaneEvents

/-! The rules of the UE IP address management of 23.501 5.8.1 and 5.8.2.2: the PDU session type, the allocation of the addresses and prefixes, autoconfiguration and prefix delegation. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfShouldAnswerResolution.table : List (Line PlaneDeed PlaneCase) := [(.answersResolutionItself, [.proxyAskedForEthernetDnn, .resolutionRequestArrives], [])]
/-- When the SMF asked it to proxy ARP or IPv6 Neighbour Solicitation for an Ethernet DNN, the UPF answers such a request itself. -/
abbrev upfShouldAnswerResolution : Rule (Conduct PlaneDeed PlaneCase [.answersResolutionItself]) where
  sources := [⟨"23.501", "5.8.1"⟩]
  strength := .should
  actors := ["UPF"]
  applies x := x.called upfShouldAnswerResolution.table = true
  demands x := x.done = true
  respected := ⟨.answersResolutionItself, [.proxyAskedForEthernetDnn, .resolutionRequestArrives], true⟩
  broken := ⟨.answersResolutionItself, [.proxyAskedForEthernetDnn, .resolutionRequestArrives], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfShouldAnswerResolution.watch : Watch upfShouldAnswerResolution where read := planeConducts [.answersResolutionItself]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMaySteerByDetection.table : List (Line PlaneDeed PlaneCase) := [(.steersByDetection, [.detectionFeature], []), (.steersByDetection, [.reportingFeature], []), (.steersByDetection, [.qosFeature], []), (.steersByDetection, [.routingFeature], [])]
/-- The SMF may use the traffic detection of the UPF to steer at least traffic detection, traffic reporting, QoS enforcement and traffic routing in the UPF. -/
abbrev smfMaySteerByDetection : Rule (Conduct PlaneDeed PlaneCase [.steersByDetection]) where
  sources := [⟨"23.501", "5.8.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMaySteerByDetection.table = true
  demands x := x.done = true
  respected := ⟨.steersByDetection, [.detectionFeature], true⟩
  broken := ⟨.steersByDetection, [.detectionFeature], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMaySteerByDetection.watch : Watch smfMaySteerByDetection where read := planeConducts [.steersByDetection]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ulClKeepsOneAddress.table : List (Line PlaneDeed PlaneCase) := [(.allocatesAnotherAddress, [.singleAddressSession, .severalAnchorsByUlCl], [])]
/-- A PDU session of type IPv4, IPv4v6, or IPv6 without multi-homing does not get a second IPv4 address or IPv6 prefix when an uplink classifier brings several anchors. -/
abbrev ulClKeepsOneAddress : Rule (Conduct PlaneDeed PlaneCase [.allocatesAnotherAddress]) where
  sources := [⟨"23.501", "5.8.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called ulClKeepsOneAddress.table = true
  demands x := x.done = false
  respected := ⟨.allocatesAnotherAddress, [.singleAddressSession, .severalAnchorsByUlCl], false⟩
  broken := ⟨.allocatesAnotherAddress, [.singleAddressSession, .severalAnchorsByUlCl], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulClKeepsOneAddress.watch : Watch ulClKeepsOneAddress where read := planeConducts [.allocatesAnotherAddress]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ueRequestsTheType.table : List (Line PlaneDeed PlaneCase) := [(.requestsTheRuleType, [.matchingRuleWithIpType, .typeInIpStack], []), (.requestsTheMatchAllType, [.noSpecificRuleMatches, .matchAllRuleExists, .typeInIpStack], []), (.requestsIpv4v6, [.noSpecificRuleMatches, .noMatchAllRule, .stackBothVersions], []), (.requestsIpv4v6, [.noSpecificRuleMatches, .noMatchAllRule, .stackUnknown], []), (.requestsIpv4, [.noSpecificRuleMatches, .noMatchAllRule, .stackOnlyIpv4], []), (.requestsIpv6, [.noSpecificRuleMatches, .noMatchAllRule, .stackOnlyIpv6], [])]
/-- The UE asks for the type of a matching URSP rule or UE local configuration with an IP type, if its IP stack supports it; else for the type of the URSP rule that matches everything, if there is one and its stack supports it; else IPv4v6 if it supports both versions or does not know, IPv4 if it supports only IPv4, IPv6 if it supports only IPv6. -/
abbrev ueRequestsTheType : Rule (Conduct PlaneDeed PlaneCase [.requestsTheRuleType, .requestsTheMatchAllType, .requestsIpv4v6, .requestsIpv4, .requestsIpv6]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called ueRequestsTheType.table = true
  demands x := x.done = true
  respected := ⟨.requestsTheRuleType, [.matchingRuleWithIpType, .typeInIpStack], true⟩
  broken := ⟨.requestsTheRuleType, [.matchingRuleWithIpType, .typeInIpStack], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRequestsTheType.watch : Watch ueRequestsTheType where read := planeConducts [.requestsTheRuleType, .requestsTheMatchAllType, .requestsIpv4v6, .requestsIpv4, .requestsIpv6]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayListRefusedTypes.table : List (Line PlaneDeed PlaneCase) := [(.listsRefusedTypes, [.answeringTheUe], [])]
/-- In its answer, the SMF may name the PDU session types that the DNN and S-NSSAI do not allow. -/
abbrev smfMayListRefusedTypes : Rule (Conduct PlaneDeed PlaneCase [.listsRefusedTypes]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayListRefusedTypes.table = true
  demands x := x.done = true
  respected := ⟨.listsRefusedTypes, [.answeringTheUe], true⟩
  broken := ⟨.listsRefusedTypes, [.answeringTheUe], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayListRefusedTypes.watch : Watch smfMayListRefusedTypes where read := planeConducts [.listsRefusedTypes]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ueAvoidsRefusedTypes.table : List (Line PlaneDeed PlaneCase) := [(.requestsARefusedType, [.typeNamedNotAllowed], [])]
/-- The UE does not ask the same DNN and S-NSSAI for another PDU session of a type that the network named as not allowed. -/
abbrev ueAvoidsRefusedTypes : Rule (Conduct PlaneDeed PlaneCase [.requestsARefusedType]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called ueAvoidsRefusedTypes.table = true
  demands x := x.done = false
  respected := ⟨.requestsARefusedType, [.typeNamedNotAllowed], false⟩
  broken := ⟨.requestsARefusedType, [.typeNamedNotAllowed], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAvoidsRefusedTypes.watch : Watch ueAvoidsRefusedTypes where read := planeConducts [.requestsARefusedType]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ueMayAskTheOtherVersion.table : List (Line PlaneDeed PlaneCase) := [(.requestsTheOtherVersion, [.needsOtherSingleVersion], [.typeNamedNotAllowed])]
/-- When its first PDU session has one type and it needs another single IP version, the UE may establish a second PDU session of that type to the same DNN and S-NSSAI, unless the network named that type as not allowed. -/
abbrev ueMayAskTheOtherVersion : Rule (Conduct PlaneDeed PlaneCase [.requestsTheOtherVersion]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.called ueMayAskTheOtherVersion.table = true
  demands x := x.done = true
  respected := ⟨.requestsTheOtherVersion, [.needsOtherSingleVersion], true⟩
  broken := ⟨.requestsTheOtherVersion, [.needsOtherSingleVersion], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayAskTheOtherVersion.watch : Watch ueMayAskTheOtherVersion where read := planeConducts [.requestsTheOtherVersion]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def addressesFollowTheType.table : List (Line PlaneDeed PlaneCase) := [(.managesAddressesByTheType, [.typeSelected], []), (.allocatesAnIpv4Address, [.ipv4Selected], []), (.allocatesAnIpv4Address, [.ipv4v6Selected], []), (.allocatesAnIpv6Prefix, [.ipv6Selected], []), (.allocatesAnIpv6Prefix, [.ipv4v6Selected], []), (.handlesAddressMessages, [.addressMessageFromUe], [])]
/-- The SMF bases the IP address management on the selected type: an IPv4 address for IPv4, an IPv6 prefix for IPv6, both for IPv4v6. It processes the address management messages of the UE, keeps their state and answers them. -/
abbrev addressesFollowTheType : Rule (Conduct PlaneDeed PlaneCase [.managesAddressesByTheType, .allocatesAnIpv4Address, .allocatesAnIpv6Prefix, .handlesAddressMessages]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called addressesFollowTheType.table = true
  demands x := x.done = true
  respected := ⟨.managesAddressesByTheType, [.typeSelected], true⟩
  broken := ⟨.managesAddressesByTheType, [.typeSelected], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressesFollowTheType.watch : Watch addressesFollowTheType where read := planeConducts [.managesAddressesByTheType, .allocatesAnIpv4Address, .allocatesAnIpv6Prefix, .handlesAddressMessages]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def addressesStayInTheType.table : List (Line PlaneDeed PlaneCase) := [(.allocatesAnIpv6Prefix, [.ipv4Selected], []), (.allocatesAnIpv4Address, [.ipv6Selected], [])]
/-- No IPv6 prefix is allocated for the type IPv4, and no IPv4 address for the type IPv6. -/
abbrev addressesStayInTheType : Rule (Conduct PlaneDeed PlaneCase [.allocatesAnIpv6Prefix, .allocatesAnIpv4Address]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called addressesStayInTheType.table = true
  demands x := x.done = false
  respected := ⟨.allocatesAnIpv6Prefix, [.ipv4Selected], false⟩
  broken := ⟨.allocatesAnIpv6Prefix, [.ipv4Selected], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressesStayInTheType.watch : Watch addressesStayInTheType where read := planeConducts [.allocatesAnIpv6Prefix, .allocatesAnIpv4Address]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def autoconfigurationIsSupported.table : List (Line PlaneDeed PlaneCase) := [(.allocatesPrefixByAutoconfiguration, [.ipv6Supported], [])]
/-- Where IPv6 is supported, the allocation of a /64 IPv6 prefix through stateless address autoconfiguration is supported. -/
abbrev autoconfigurationIsSupported : Rule (Conduct PlaneDeed PlaneCase [.allocatesPrefixByAutoconfiguration]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["5GC", "UE", "SMF"]
  applies x := x.called autoconfigurationIsSupported.table = true
  demands x := x.done = true
  respected := ⟨.allocatesPrefixByAutoconfiguration, [.ipv6Supported], true⟩
  broken := ⟨.allocatesPrefixByAutoconfiguration, [.ipv6Supported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def autoconfigurationIsSupported.watch : Watch autoconfigurationIsSupported where read := planeConducts [.allocatesPrefixByAutoconfiguration]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def dhcpv6MayBeSupported.table : List (Line PlaneDeed PlaneCase) := [(.configuresByStatelessDhcpv6, [.ipv6Supported], []), (.delegatesByDhcpv6, [.ipv6Supported], [])]
/-- IPv6 parameters may be configured through stateless DHCPv6, and further prefixes of the PDU session may be delegated through DHCPv6. -/
abbrev dhcpv6MayBeSupported : Rule (Conduct PlaneDeed PlaneCase [.configuresByStatelessDhcpv6, .delegatesByDhcpv6]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["5GC", "UE", "SMF"]
  applies x := x.called dhcpv6MayBeSupported.table = true
  demands x := x.done = true
  respected := ⟨.configuresByStatelessDhcpv6, [.ipv6Supported], true⟩
  broken := ⟨.configuresByStatelessDhcpv6, [.ipv6Supported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dhcpv6MayBeSupported.watch : Watch dhcpv6MayBeSupported where read := planeConducts [.configuresByStatelessDhcpv6, .delegatesByDhcpv6]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ueMayChooseIpv4Way.table : List (Line PlaneDeed PlaneCase) := [(.asksIpv4InEstablishment, [.sessionEstablishing], []), (.asksIpv4ByDhcpv4, [.sessionEstablishing], [])]
/-- The UE may say in the Protocol Configuration Options that it wants its IPv4 address in the establishment, or through DHCPv4 after it. -/
abbrev ueMayChooseIpv4Way : Rule (Conduct PlaneDeed PlaneCase [.asksIpv4InEstablishment, .asksIpv4ByDhcpv4]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.called ueMayChooseIpv4Way.table = true
  demands x := x.done = true
  respected := ⟨.asksIpv4InEstablishment, [.sessionEstablishing], true⟩
  broken := ⟨.asksIpv4InEstablishment, [.sessionEstablishing], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayChooseIpv4Way.watch : Watch ueMayChooseIpv4Way where read := planeConducts [.asksIpv4InEstablishment, .asksIpv4ByDhcpv4]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def networkMayGiveNullIpv4.table : List (Line PlaneDeed PlaneCase) := [(.givesTheNullIpv4, [.ueAskedDhcpv4, .dhcpv4Allowed], [])]
/-- When the UE wants DHCPv4 and the 5GC supports and allows it, the network may answer with the IPv4 address 0.0.0.0. -/
abbrev networkMayGiveNullIpv4 : Rule (Conduct PlaneDeed PlaneCase [.givesTheNullIpv4]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["network", "SMF"]
  applies x := x.called networkMayGiveNullIpv4.table = true
  demands x := x.done = true
  respected := ⟨.givesTheNullIpv4, [.ueAskedDhcpv4, .dhcpv4Allowed], true⟩
  broken := ⟨.givesTheNullIpv4, [.ueAskedDhcpv4, .dhcpv4Allowed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMayGiveNullIpv4.watch : Watch networkMayGiveNullIpv4 where read := planeConducts [.givesTheNullIpv4]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ueShouldTakeGivenIpv4.table : List (Line PlaneDeed PlaneCase) := [(.acceptsTheGivenIpv4, [.ueAskedDhcpv4, .ipv4GivenInEstablishment], [])]
/-- A UE that asked for DHCPv4 but got an IPv4 address in the establishment takes this address. -/
abbrev ueShouldTakeGivenIpv4 : Rule (Conduct PlaneDeed PlaneCase [.acceptsTheGivenIpv4]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.called ueShouldTakeGivenIpv4.table = true
  demands x := x.done = true
  respected := ⟨.acceptsTheGivenIpv4, [.ueAskedDhcpv4, .ipv4GivenInEstablishment], true⟩
  broken := ⟨.acceptsTheGivenIpv4, [.ueAskedDhcpv4, .ipv4GivenInEstablishment], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueShouldTakeGivenIpv4.watch : Watch ueShouldTakeGivenIpv4 where read := planeConducts [.acceptsTheGivenIpv4]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfServesDhcpAndInformsPcf.table : List (Line PlaneDeed PlaneCase) := [(.tellsThePcfTheIpv4, [.dynamicPolicy, .pcfNotToldAtEstablishment, .ipv4Allocated], []), (.tellsThePcfTheIpv4Release, [.dynamicPolicy, .ipv4Released], []), (.servesDhcpToTheUe, [.dhcpConfiguration], []), (.actsAsDhcpClient, [.externalDhcp], [])]
/-- With dynamic policy provisioning, the SMF tells the PCF an IPv4 address allocated that the PCF did not learn at the establishment, and tells it when the address is de-allocated. The SMF is the DHCP server of the UE, and the DHCP client towards a DHCP server of the external data network. -/
abbrev smfServesDhcpAndInformsPcf : Rule (Conduct PlaneDeed PlaneCase [.tellsThePcfTheIpv4, .tellsThePcfTheIpv4Release, .servesDhcpToTheUe, .actsAsDhcpClient]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfServesDhcpAndInformsPcf.table = true
  demands x := x.done = true
  respected := ⟨.tellsThePcfTheIpv4, [.dynamicPolicy, .pcfNotToldAtEstablishment, .ipv4Allocated], true⟩
  broken := ⟨.tellsThePcfTheIpv4, [.dynamicPolicy, .pcfNotToldAtEstablishment, .ipv4Allocated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfServesDhcpAndInformsPcf.watch : Watch smfServesDhcpAndInformsPcf where read := planeConducts [.tellsThePcfTheIpv4, .tellsThePcfTheIpv4Release, .servesDhcpToTheUe, .actsAsDhcpClient]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def staticAddressesMayBeUsed.table : List (Line PlaneDeed PlaneCase) := [(.allocatesStaticAddress, [.staticInSubscription], []), (.allocatesStaticAddress, [.staticConfigured], []), (.provisionsStaticThroughNef, [], []), (.releasesForReestablishment, [.staticAddressChanged], [])]
/-- The 5GC may allocate a static address or prefix from the subscription in the UDM or from the configuration for the subscriber, DNN and S-NSSAI, and may provision a static one in the UDM through the NEF. When the static address of the subscription is added, removed or changed, the SMF may release the PDU session and ask for its re-establishment. -/
abbrev staticAddressesMayBeUsed : Rule (Conduct PlaneDeed PlaneCase [.allocatesStaticAddress, .provisionsStaticThroughNef, .releasesForReestablishment]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["5GC", "SMF"]
  applies x := x.called staticAddressesMayBeUsed.table = true
  demands x := x.done = true
  respected := ⟨.allocatesStaticAddress, [.staticInSubscription], true⟩
  broken := ⟨.allocatesStaticAddress, [.staticInSubscription], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staticAddressesMayBeUsed.watch : Watch staticAddressesMayBeUsed where read := planeConducts [.allocatesStaticAddress, .provisionsStaticThroughNef, .releasesForReestablishment]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ipIndexMayBeGiven.table : List (Line PlaneDeed PlaneCase) := [(.givesTheIpIndex, [.ipSessionEstablishing], [.fromThePcf]), (.givesTheIpIndex, [.fromThePcf, .pcfAddressNotYetKnown], [.pcfAddressKnown])]
/-- During the establishment of an IP PDU session, the UDM may give the SMF a Subscriber's IP Index; the PCF, or the H-PCF in home routed roaming, may give one when it was not yet given the UE IP address at the start of the SM policy association. -/
abbrev ipIndexMayBeGiven : Rule (Conduct PlaneDeed PlaneCase [.givesTheIpIndex]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["UDM", "PCF", "H-PCF"]
  applies x := x.called ipIndexMayBeGiven.table = true
  demands x := x.done = true
  respected := ⟨.givesTheIpIndex, [.ipSessionEstablishing], true⟩
  broken := ⟨.givesTheIpIndex, [.ipSessionEstablishing], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipIndexMayBeGiven.watch : Watch ipIndexMayBeGiven where read := planeConducts [.givesTheIpIndex]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pcfIndexOnlyWithoutAddress.table : List (Line PlaneDeed PlaneCase) := [(.givesTheIpIndex, [.fromThePcf, .pcfAddressKnown], [.pcfAddressNotYetKnown])]
/-- The PCF gives no Subscriber's IP Index when the UE IP address was already allocated and given to it at the start of the SM policy association. -/
abbrev pcfIndexOnlyWithoutAddress : Rule (Conduct PlaneDeed PlaneCase [.givesTheIpIndex]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["PCF", "H-PCF"]
  applies x := x.called pcfIndexOnlyWithoutAddress.table = true
  demands x := x.done = false
  respected := ⟨.givesTheIpIndex, [.fromThePcf, .pcfAddressKnown], false⟩
  broken := ⟨.givesTheIpIndex, [.fromThePcf, .pcfAddressKnown], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfIndexOnlyWithoutAddress.watch : Watch pcfIndexOnlyWithoutAddress where read := planeConducts [.givesTheIpIndex]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pcfIndexWins.table : List (Line PlaneDeed PlaneCase) := [(.appliesThePcfIndex, [.indexFromBoth], [])]
/-- An SMF that got a Subscriber's IP Index from both the UDM and the PCF applies the one of the PCF. -/
abbrev pcfIndexWins : Rule (Conduct PlaneDeed PlaneCase [.appliesThePcfIndex]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF", "H-SMF"]
  applies x := x.called pcfIndexWins.table = true
  demands x := x.done = true
  respected := ⟨.appliesThePcfIndex, [.indexFromBoth], true⟩
  broken := ⟨.appliesThePcfIndex, [.indexFromBoth], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfIndexWins.watch : Watch pcfIndexWins where read := planeConducts [.appliesThePcfIndex]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def addressMayComeFromSeveralPlaces.table : List (Line PlaneDeed PlaneCase) := [(.choosesAllocationByIndex, [.severalAllocationWays], []), (.allocatesFromAnchorPool, [.noStaticAddress], []), (.takesAddressFromUpf, [.noStaticAddress], []), (.takesAddressFromDn, [.noStaticAddress], []), (.givesAPoolId, [.addressFromDn], [])]
/-- The SMF may use the Subscriber's IP Index to choose among several ways of allocation. Without a static address, it may allocate from a pool of the selected anchor, or obtain the address from the UPF or from the external data network; with an external DHCP or DN-AAA server it may give an IP address pool ID. -/
abbrev addressMayComeFromSeveralPlaces : Rule (Conduct PlaneDeed PlaneCase [.choosesAllocationByIndex, .allocatesFromAnchorPool, .takesAddressFromUpf, .takesAddressFromDn, .givesAPoolId]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called addressMayComeFromSeveralPlaces.table = true
  demands x := x.done = true
  respected := ⟨.choosesAllocationByIndex, [.severalAllocationWays], true⟩
  broken := ⟨.choosesAllocationByIndex, [.severalAllocationWays], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressMayComeFromSeveralPlaces.watch : Watch addressMayComeFromSeveralPlaces where read := planeConducts [.choosesAllocationByIndex, .allocatesFromAnchorPool, .takesAddressFromUpf, .takesAddressFromDn, .givesAPoolId]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def allocationFromElsewhereNeedsNoStatic.table : List (Line PlaneDeed PlaneCase) := [(.allocatesFromAnchorPool, [], [.noStaticAddress]), (.takesAddressFromUpf, [], [.noStaticAddress])]
/-- Neither the pool of the anchor nor the UPF allocates the address when a static address is used. -/
abbrev allocationFromElsewhereNeedsNoStatic : Rule (Conduct PlaneDeed PlaneCase [.allocatesFromAnchorPool, .takesAddressFromUpf]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called allocationFromElsewhereNeedsNoStatic.table = true
  demands x := x.done = false
  respected := ⟨.allocatesFromAnchorPool, [], false⟩
  broken := ⟨.allocatesFromAnchorPool, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationFromElsewhereNeedsNoStatic.watch : Watch allocationFromElsewhereNeedsNoStatic where read := planeConducts [.allocatesFromAnchorPool, .takesAddressFromUpf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfFollowsTheAllocator.table : List (Line PlaneDeed PlaneCase) := [(.asksTheUpfOverN4, [.addressFromUpf], []), (.sendsAddressRequestsToDn, [.addressFromDn], [])]
/-- When the UPF gives the address, the SMF obtains it through N4 procedures; when the external data network gives it, the SMF also sends the allocation, renewal and release requests to the DHCP or DN-AAA server and keeps their state. -/
abbrev smfFollowsTheAllocator : Rule (Conduct PlaneDeed PlaneCase [.asksTheUpfOverN4, .sendsAddressRequestsToDn]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfFollowsTheAllocator.table = true
  demands x := x.done = true
  respected := ⟨.asksTheUpfOverN4, [.addressFromUpf], true⟩
  broken := ⟨.asksTheUpfOverN4, [.addressFromUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfFollowsTheAllocator.watch : Watch smfFollowsTheAllocator where read := planeConducts [.asksTheUpfOverN4, .sendsAddressRequestsToDn]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayPickUpfByAllocation.table : List (Line PlaneDeed PlaneCase) := [(.selectsUpfByAllocation, [.configuredForUpfAddresses], []), (.allocatesItselfInstead, [.configuredForUpfAddresses, .noFittingUpfAllocates, .configuredToAllocate], [])]
/-- An SMF configured to obtain the addresses from the UPF may choose a UPF by its support of that; if no appropriate UPF supports it, it may allocate the addresses itself when configured to. -/
abbrev smfMayPickUpfByAllocation : Rule (Conduct PlaneDeed PlaneCase [.selectsUpfByAllocation, .allocatesItselfInstead]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayPickUpfByAllocation.table = true
  demands x := x.done = true
  respected := ⟨.selectsUpfByAllocation, [.configuredForUpfAddresses], true⟩
  broken := ⟨.selectsUpfByAllocation, [.configuredForUpfAddresses], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayPickUpfByAllocation.watch : Watch smfMayPickUpfByAllocation where read := planeConducts [.selectsUpfByAllocation, .allocatesItselfInstead]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfAllocatesOnlyIfConfigured.table : List (Line PlaneDeed PlaneCase) := [(.allocatesItselfInstead, [.noFittingUpfAllocates, .notConfiguredToAllocate], [])]
/-- An SMF that is not configured to allocate addresses does not do it when no appropriate UPF can. -/
abbrev smfAllocatesOnlyIfConfigured : Rule (Conduct PlaneDeed PlaneCase [.allocatesItselfInstead]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfAllocatesOnlyIfConfigured.table = true
  demands x := x.done = false
  respected := ⟨.allocatesItselfInstead, [.noFittingUpfAllocates, .notConfiguredToAllocate], false⟩
  broken := ⟨.allocatesItselfInstead, [.noFittingUpfAllocates, .notConfiguredToAllocate], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAllocatesOnlyIfConfigured.watch : Watch smfAllocatesOnlyIfConfigured where read := planeConducts [.allocatesItselfInstead]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfMayGiveDnsAndNat.table : List (Line PlaneDeed PlaneCase) := [(.givesDnsServerInformation, [.allocatingAddress, .dnsInformationConfigured], []), (.translatesAddresses, [], [])]
/-- A UPF that allocates a UE IP address may give the SMF the DNS server information, and possibly DNS security information, that it has configured for the network instance. The UPF may use NAT between the UE and the data network. -/
abbrev upfMayGiveDnsAndNat : Rule (Conduct PlaneDeed PlaneCase [.givesDnsServerInformation, .translatesAddresses]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .may
  actors := ["UPF"]
  applies x := x.called upfMayGiveDnsAndNat.table = true
  demands x := x.done = true
  respected := ⟨.givesDnsServerInformation, [.allocatingAddress, .dnsInformationConfigured], true⟩
  broken := ⟨.givesDnsServerInformation, [.allocatingAddress, .dnsInformationConfigured], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfMayGiveDnsAndNat.watch : Watch upfMayGiveDnsAndNat where read := planeConducts [.givesDnsServerInformation, .translatesAddresses]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def dnsInformationOnlyIfConfigured.table : List (Line PlaneDeed PlaneCase) := [(.givesDnsServerInformation, [.allocatingAddress, .noDnsInformationConfigured], [])]
/-- A UPF does not give DNS server information that is not in its local configuration. -/
abbrev dnsInformationOnlyIfConfigured : Rule (Conduct PlaneDeed PlaneCase [.givesDnsServerInformation]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called dnsInformationOnlyIfConfigured.table = true
  demands x := x.done = false
  respected := ⟨.givesDnsServerInformation, [.allocatingAddress, .noDnsInformationConfigured], false⟩
  broken := ⟨.givesDnsServerInformation, [.allocatingAddress, .noDnsInformationConfigured], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnsInformationOnlyIfConfigured.watch : Watch dnsInformationOnlyIfConfigured where read := planeConducts [.givesDnsServerInformation]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ueMaySolicitAndProbe.table : List (Line PlaneDeed PlaneCase) := [(.solicitsAdvertisement, [.statelessAutoconfiguration, .afterEstablishment], []), (.changesTheIdentifier, [], []), (.checksReachability, [], [])]
/-- With stateless autoconfiguration, the UE may send a Router Solicitation once the PDU session is established; it may change for privacy the interface identifier of its full addresses, and may probe the reachability of the SMF with Neighbor Solicitations. -/
abbrev ueMaySolicitAndProbe : Rule (Conduct PlaneDeed PlaneCase [.solicitsAdvertisement, .changesTheIdentifier, .checksReachability]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.called ueMaySolicitAndProbe.table = true
  demands x := x.done = true
  respected := ⟨.solicitsAdvertisement, [.statelessAutoconfiguration, .afterEstablishment], true⟩
  broken := ⟨.solicitsAdvertisement, [.statelessAutoconfiguration, .afterEstablishment], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMaySolicitAndProbe.watch : Watch ueMaySolicitAndProbe where read := planeConducts [.solicitsAdvertisement, .changesTheIdentifier, .checksReachability]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfAdvertisesThePrefix.table : List (Line PlaneDeed PlaneCase) := [(.putsThePrefixInAdvertisements, [.sendsAdvertisement], []), (.givesAnInterfaceIdentifier, [.statelessAutoconfiguration, .firstPrefixOfSession], []), (.recordsSupiAndPrefix, [.prefixAllocated], []), (.answersNeighborSolicitation, [.solicitationFromUe], [])]
/-- With stateless autoconfiguration, the Router Advertisements carry the IPv6 prefix, the SMF gives the UE an interface identifier for the prefix of the establishment, records the SUPI of the prefix allocated, and answers a Neighbor Solicitation of the UE with a Neighbor Advertisement. -/
abbrev smfAdvertisesThePrefix : Rule (Conduct PlaneDeed PlaneCase [.putsThePrefixInAdvertisements, .givesAnInterfaceIdentifier, .recordsSupiAndPrefix, .answersNeighborSolicitation]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfAdvertisesThePrefix.table = true
  demands x := x.done = true
  respected := ⟨.putsThePrefixInAdvertisements, [.sendsAdvertisement], true⟩
  broken := ⟨.putsThePrefixInAdvertisements, [.sendsAdvertisement], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAdvertisesThePrefix.watch : Watch smfAdvertisesThePrefix where read := planeConducts [.putsThePrefixInAdvertisements, .givesAnInterfaceIdentifier, .recordsSupiAndPrefix, .answersNeighborSolicitation]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def noIdentifierForNewAnchor.table : List (Line PlaneDeed PlaneCase) := [(.givesAnInterfaceIdentifier, [.prefixForNewAnchor], [.firstPrefixOfSession])]
/-- The SMF gives no interface identifier for the new prefix of a new anchor of a multi-homed PDU session. -/
abbrev noIdentifierForNewAnchor : Rule (Conduct PlaneDeed PlaneCase [.givesAnInterfaceIdentifier]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called noIdentifierForNewAnchor.table = true
  demands x := x.done = false
  respected := ⟨.givesAnInterfaceIdentifier, [.prefixForNewAnchor], false⟩
  broken := ⟨.givesAnInterfaceIdentifier, [.prefixForNewAnchor], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIdentifierForNewAnchor.watch : Watch noIdentifierForNewAnchor where read := planeConducts [.givesAnInterfaceIdentifier]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ueUsesTheGivenIdentifier.table : List (Line PlaneDeed PlaneCase) := [(.usesTheGivenIdentifier, [.identifierGiven], [])]
/-- The UE configures its link-local address with the interface identifier that the SMF gave. -/
abbrev ueUsesTheGivenIdentifier : Rule (Conduct PlaneDeed PlaneCase [.usesTheGivenIdentifier]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called ueUsesTheGivenIdentifier.table = true
  demands x := x.done = true
  respected := ⟨.usesTheGivenIdentifier, [.identifierGiven], true⟩
  broken := ⟨.usesTheGivenIdentifier, [.identifierGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueUsesTheGivenIdentifier.watch : Watch ueUsesTheGivenIdentifier where read := planeConducts [.usesTheGivenIdentifier]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ueAvoidsItsIdentities.table : List (Line PlaneDeed PlaneCase) := [(.baseIdentifierOnUeIds, [.buildsInterfaceIdentifier], [])]
/-- The UE never derives an interface identifier from the identifiers that 23.003 defines. -/
abbrev ueAvoidsItsIdentities : Rule (Conduct PlaneDeed PlaneCase [.baseIdentifierOnUeIds]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called ueAvoidsItsIdentities.table = true
  demands x := x.done = false
  respected := ⟨.baseIdentifierOnUeIds, [.buildsInterfaceIdentifier], false⟩
  broken := ⟨.baseIdentifierOnUeIds, [.buildsInterfaceIdentifier], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAvoidsItsIdentities.watch : Watch ueAvoidsItsIdentities where read := planeConducts [.baseIdentifierOnUeIds]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def shorterPrefixMayBeDelegated.table : List (Line PlaneDeed PlaneCase) := [(.assignsAShorterPrefix, [], []), (.takesDelegationSpace, [.delegationSpaceGiven], []), (.asksRapidCommit, [.solicitsPrefixes], [])]
/-- A PDU session may get one network prefix shorter than /64; the SMF may take it from a local pool, the PSA UPF or the external data network as configured; the UE may ask for the two-message exchange with RAPID_COMMIT. -/
abbrev shorterPrefixMayBeDelegated : Rule (Conduct PlaneDeed PlaneCase [.assignsAShorterPrefix, .takesDelegationSpace, .asksRapidCommit]) where
  sources := [⟨"23.501", "5.8.2.2.4"⟩]
  strength := .may
  actors := ["SMF", "UE"]
  applies x := x.called shorterPrefixMayBeDelegated.table = true
  demands x := x.done = true
  respected := ⟨.assignsAShorterPrefix, [], true⟩
  broken := ⟨.assignsAShorterPrefix, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shorterPrefixMayBeDelegated.watch : Watch shorterPrefixMayBeDelegated where read := planeConducts [.assignsAShorterPrefix, .takesDelegationSpace, .asksRapidCommit]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def delegationIsAggregatedAndExcluded.table : List (Line PlaneDeed PlaneCase) := [(.keepsSpaceAggregatable, [.delegationSpaceGiven], []), (.excludesTheSessionPrefix, [.ueSupportsExclusion, .delegatedHoldsSessionPrefix], []), (.asksPrefixExclusion, [.solicitsPrefixes, .ueSupportsExclusion], []), (.followsRfc6603, [.exclusionUsed], [])]
/-- The space of the PDU session sums up as one prefix. The SMF uses prefix exclusion when the UE supports it and the delegated prefix holds the /64 of the session; the UE asks for OPTION_PD_EXCLUDE in OPTION_ORO when it solicits prefixes and supports exclusion; prefix exclusion follows RFC 6603. -/
abbrev delegationIsAggregatedAndExcluded : Rule (Conduct PlaneDeed PlaneCase [.keepsSpaceAggregatable, .excludesTheSessionPrefix, .asksPrefixExclusion, .followsRfc6603]) where
  sources := [⟨"23.501", "5.8.2.2.4"⟩]
  strength := .must
  actors := ["SMF", "UE"]
  applies x := x.called delegationIsAggregatedAndExcluded.table = true
  demands x := x.done = true
  respected := ⟨.keepsSpaceAggregatable, [.delegationSpaceGiven], true⟩
  broken := ⟨.keepsSpaceAggregatable, [.delegationSpaceGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegationIsAggregatedAndExcluded.watch : Watch delegationIsAggregatedAndExcluded where read := planeConducts [.keepsSpaceAggregatable, .excludesTheSessionPrefix, .asksPrefixExclusion, .followsRfc6603]

end FiveG.UserPlane
