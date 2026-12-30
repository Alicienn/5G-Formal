import FiveG.UserPlane.PlaneEvents

/-! The rules of 23.501 5.8.2.2 on the selection of the PDU session type, the path of the address through the nodes, the routing rules of a multi-homed session, the Router Advertisements and the delegation of prefixes. -/
namespace FiveG.UserPlane

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ueRequestsTheType.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.typeRequest, [.matchingRuleWithIpType, .typeInIpStack], [], [.copies .sessionType .typeOfRule]), (.typeRequest, [.noSpecificRuleMatches, .matchAllRuleExists, .typeInIpStack], [], [.copies .sessionType .typeOfRule]), (.typeRequest, [.noSpecificRuleMatches, .noMatchAllRule, .stackBothVersions], [], [.equals .sessionType [3]]), (.typeRequest, [.noSpecificRuleMatches, .noMatchAllRule, .stackUnknown], [], [.equals .sessionType [3]]), (.typeRequest, [.noSpecificRuleMatches, .noMatchAllRule, .stackOnlyIpv4], [], [.equals .sessionType [1]]), (.typeRequest, [.noSpecificRuleMatches, .noMatchAllRule, .stackOnlyIpv6], [], [.equals .sessionType [2]])]
/-- The UE asks for the type of a matching URSP rule or UE local configuration with an IP type, if its IP stack supports it; else for the type of the URSP rule that matches everything, if there is one and its stack supports it; else IPv4v6 if it supports both versions or does not know, IPv4 if it supports only IPv4, IPv6 if it supports only IPv6. -/
abbrev ueRequestsTheType : Rule (Writing PlaneMessage PlaneItem PlaneCase [.typeRequest]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called ueRequestsTheType.table = true ∧ x.sent = true
  demands x := x.fits ueRequestsTheType.table = true
  respected := ⟨.typeRequest, [.matchingRuleWithIpType, .typeInIpStack], [(.typeOfRule, [11])], [(.sessionType, [11])], true⟩
  broken := ⟨.typeRequest, [.matchingRuleWithIpType, .typeInIpStack], [(.typeOfRule, [11])], [(.sessionType, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRequestsTheType.watch : Watch ueRequestsTheType where read := planeWritings [.typeRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def smfSelectsTheType.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.typeChoice, [.asksOneVersion, .dnnSupportsIt], [], [.copies .sessionType .typeOfUe]), (.typeChoice, [.asksBothVersions], [], [.has .sessionType, .atMost .sessionType 3])]
/-- The SMF selects the type requested when the UE asks for IPv4 or IPv6 and the DNN supports this version. For IPv4v6, it selects one of the three IP types. -/
abbrev smfSelectsTheType : Rule (Writing PlaneMessage PlaneItem PlaneCase [.typeChoice]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF", "H-SMF"]
  applies x := x.called smfSelectsTheType.table = true ∧ x.sent = true
  demands x := x.fits smfSelectsTheType.table = true
  respected := ⟨.typeChoice, [.asksOneVersion, .dnnSupportsIt], [(.typeOfUe, [11])], [(.sessionType, [11])], true⟩
  broken := ⟨.typeChoice, [.asksOneVersion, .dnnSupportsIt], [(.typeOfUe, [11])], [(.sessionType, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfSelectsTheType.watch : Watch smfSelectsTheType where read := planeWritings [.typeChoice]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def visitedSmfPassesTheTypes.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.createRequestToHome, [.homeRoutedSession], [], [.copies .sessionType .typeOfUe]), (.acceptToUe, [.homeRoutedSession], [], [.copies .sessionType .typeOfHome])]
/-- In a home routed session, the V-SMF passes the type that the UE requested on to the H-SMF as it is, and sends the UE the type that the H-SMF selected. -/
abbrev visitedSmfPassesTheTypes : Rule (Writing PlaneMessage PlaneItem PlaneCase [.createRequestToHome, .acceptToUe]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["V-SMF"]
  applies x := x.called visitedSmfPassesTheTypes.table = true ∧ x.sent = true
  demands x := x.fits visitedSmfPassesTheTypes.table = true
  respected := ⟨.createRequestToHome, [.homeRoutedSession], [(.typeOfUe, [11])], [(.sessionType, [11])], true⟩
  broken := ⟨.createRequestToHome, [.homeRoutedSession], [(.typeOfUe, [11])], [(.sessionType, [12])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSmfPassesTheTypes.watch : Watch visitedSmfPassesTheTypes where read := planeWritings [.createRequestToHome, .acceptToUe]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ipv4GoesInTheAcceptance.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.acceptToUe, [.ipv4Allocated], [.ueAskedDhcpv4], [.copies .ipv4Address .allocatedIpv4])]
/-- The SMF gives the UE the IPv4 address allocated in the NAS signalling of the establishment, a static one too, unless the UE wanted DHCPv4 and the network allows it. -/
abbrev ipv4GoesInTheAcceptance : Rule (Writing PlaneMessage PlaneItem PlaneCase [.acceptToUe]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called ipv4GoesInTheAcceptance.table = true ∧ x.sent = true
  demands x := x.fits ipv4GoesInTheAcceptance.table = true
  respected := ⟨.acceptToUe, [.ipv4Allocated], [(.allocatedIpv4, [19])], [(.ipv4Address, [19])], true⟩
  broken := ⟨.acceptToUe, [.ipv4Allocated], [(.allocatedIpv4, [19])], [(.ipv4Address, [20])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipv4GoesInTheAcceptance.watch : Watch ipv4GoesInTheAcceptance where read := planeWritings [.acceptToUe]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def dhcpv4TakesTheAddressOut.table : List (Line PlaneDeed PlaneCase) := [(.givesUsableIpv4, [.ueAskedDhcpv4, .dhcpv4Allowed], [])]
/-- When the UE wants DHCPv4 and the 5GC supports and allows it, the establishment brings no IPv4 address but possibly 0.0.0.0. -/
abbrev dhcpv4TakesTheAddressOut : Rule (Conduct PlaneDeed PlaneCase [.givesUsableIpv4]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["network", "SMF"]
  applies x := x.called dhcpv4TakesTheAddressOut.table = true
  demands x := x.done = false
  respected := ⟨.givesUsableIpv4, [.ueAskedDhcpv4, .dhcpv4Allowed], false⟩
  broken := ⟨.givesUsableIpv4, [.ueAskedDhcpv4, .dhcpv4Allowed], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dhcpv4TakesTheAddressOut.watch : Watch dhcpv4TakesTheAddressOut where read := planeConducts [.givesUsableIpv4]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ueStartsDhcpv4.table : List (Line PlaneDeed PlaneCase) := [(.startsDhcpv4, [.ueAskedDhcpv4, .noUsableIpv4, .afterEstablishment], [])]
/-- A UE that asked for DHCPv4, and got no IPv4 address in the establishment, starts the allocation with DHCPv4 after it. -/
abbrev ueStartsDhcpv4 : Rule (Conduct PlaneDeed PlaneCase [.startsDhcpv4]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called ueStartsDhcpv4.table = true
  demands x := x.done = true
  respected := ⟨.startsDhcpv4, [.ueAskedDhcpv4, .noUsableIpv4, .afterEstablishment], true⟩
  broken := ⟨.startsDhcpv4, [.ueAskedDhcpv4, .noUsableIpv4, .afterEstablishment], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStartsDhcpv4.watch : Watch ueStartsDhcpv4 where read := planeConducts [.startsDhcpv4]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfArrangesDhcp.table : List (Line PlaneDeed PlaneCase) := [(.choosesDhcpByDnnConfiguration, [.noAllocationRequest], []), (.asksAnchorToForwardDhcp, [.dhcpConfiguration], []), (.asksN6UpfToForwardDhcp, [.externalDhcp], [])]
/-- Without a request of the UE, the SMF decides from the DNN configuration whether DHCPv4 is used. It has the PSA UPF forward the DHCP packets between the UE and itself, and, with a DHCP server on the external data network, a UPF with N6 connectivity forward those between the UE, itself and this server. -/
abbrev smfArrangesDhcp : Rule (Conduct PlaneDeed PlaneCase [.choosesDhcpByDnnConfiguration, .asksAnchorToForwardDhcp, .asksN6UpfToForwardDhcp]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfArrangesDhcp.table = true
  demands x := x.done = true
  respected := ⟨.choosesDhcpByDnnConfiguration, [.noAllocationRequest], true⟩
  broken := ⟨.choosesDhcpByDnnConfiguration, [.noAllocationRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfArrangesDhcp.watch : Watch smfArrangesDhcp where read := planeConducts [.choosesDhcpByDnnConfiguration, .asksAnchorToForwardDhcp, .asksN6UpfToForwardDhcp]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfOnlyForwardsDhcp.table : List (Line PlaneDeed PlaneCase) := [(.playsADhcpPart, [.dhcpConfiguration], []), (.playsADhcpPart, [.externalDhcp], [])]
/-- The UPF has no DHCP function of its own. -/
abbrev upfOnlyForwardsDhcp : Rule (Conduct PlaneDeed PlaneCase [.playsADhcpPart]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called upfOnlyForwardsDhcp.table = true
  demands x := x.done = false
  respected := ⟨.playsADhcpPart, [.dhcpConfiguration], false⟩
  broken := ⟨.playsADhcpPart, [.dhcpConfiguration], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfOnlyForwardsDhcp.watch : Watch upfOnlyForwardsDhcp where read := planeConducts [.playsADhcpPart]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def staticAddressIsRetrieved.table : List (Line PlaneDeed PlaneCase) := [(.retrievesStaticFromUdm, [.ipSessionEstablishing, .staticInSubscription], [.staticNotInSubscription]), (.retrievesStaticFromServer, [.ipSessionEstablishing, .staticNotInSubscription, .staticInServer], [.staticInSubscription])]
/-- In the establishment, the SMF retrieves the static address or prefix from the UDM when it is stored there, and otherwise from the DHCP or DN-AAA server when it is configured in that one. -/
abbrev staticAddressIsRetrieved : Rule (Conduct PlaneDeed PlaneCase [.retrievesStaticFromUdm, .retrievesStaticFromServer]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called staticAddressIsRetrieved.table = true
  demands x := x.done = true
  respected := ⟨.retrievesStaticFromUdm, [.ipSessionEstablishing, .staticInSubscription], true⟩
  broken := ⟨.retrievesStaticFromUdm, [.ipSessionEstablishing, .staticInSubscription], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staticAddressIsRetrieved.watch : Watch staticAddressIsRetrieved where read := planeConducts [.retrievesStaticFromUdm, .retrievesStaticFromServer]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def staticAddressIsTheOneStored.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.addressAllocation, [.ipSessionEstablishing, .staticInSubscription], [.staticNotInSubscription], [.copies .address .staticAddress]), (.addressAllocation, [.ipSessionEstablishing, .staticNotInSubscription, .staticInServer], [.staticInSubscription], [.copies .address .serverAddress])]
/-- The address or prefix then allocated is the one stored in the UDM, or else the one of the DHCP or DN-AAA server. -/
abbrev staticAddressIsTheOneStored : Rule (Writing PlaneMessage PlaneItem PlaneCase [.addressAllocation]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF", "5GC"]
  applies x := x.called staticAddressIsTheOneStored.table = true ∧ x.sent = true
  demands x := x.fits staticAddressIsTheOneStored.table = true
  respected := ⟨.addressAllocation, [.ipSessionEstablishing, .staticInSubscription], [(.staticAddress, [23])], [(.address, [23])], true⟩
  broken := ⟨.addressAllocation, [.ipSessionEstablishing, .staticInSubscription], [(.staticAddress, [23])], [(.address, [24])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staticAddressIsTheOneStored.watch : Watch staticAddressIsTheOneStored where read := planeWritings [.addressAllocation]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def pcfIndexWins.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.allocationChoice, [.indexFromBoth], [], [.copies .ipIndex .pcfIndex])]
/-- An SMF that got a Subscriber's IP Index from both the UDM and the PCF applies the one of the PCF. -/
abbrev pcfIndexWins : Rule (Writing PlaneMessage PlaneItem PlaneCase [.allocationChoice]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF", "H-SMF"]
  applies x := x.called pcfIndexWins.table = true ∧ x.sent = true
  demands x := x.fits pcfIndexWins.table = true
  respected := ⟨.allocationChoice, [.indexFromBoth], [(.pcfIndex, [29])], [(.ipIndex, [29])], true⟩
  broken := ⟨.allocationChoice, [.indexFromBoth], [(.pcfIndex, [29])], [(.ipIndex, [30])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfIndexWins.watch : Watch pcfIndexWins where read := planeWritings [.allocationChoice]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def poolHasOneOwner.table : List (Line PlaneDeed PlaneCase) := [(.allocatesFromForeignPool, [.poolOfAnother], [])]
/-- An IP address pool is controlled by one entity, the SMF, the UPF or an external server: no other one allocates from it. -/
abbrev poolHasOneOwner : Rule (Conduct PlaneDeed PlaneCase [.allocatesFromForeignPool]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called poolHasOneOwner.table = true
  demands x := x.done = false
  respected := ⟨.allocatesFromForeignPool, [.poolOfAnother], false⟩
  broken := ⟨.allocatesFromForeignPool, [.poolOfAnother], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def poolHasOneOwner.watch : Watch poolHasOneOwner where read := planeConducts [.allocatesFromForeignPool]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfLearnsWhatTheUpfSupports.table : List (Line PlaneDeed PlaneCase) := [(.learnsUpfSupport, [.configuredForUpfAddresses], []), (.learnsUpfSupport, [.l2tpWanted], [])]
/-- The SMF finds out through the NRF or the N4 Association Setup whether the UPF can allocate UE IP addresses when it is configured to get them from the UPF, and whether it supports L2TP when L2TP is to be used. -/
abbrev smfLearnsWhatTheUpfSupports : Rule (Conduct PlaneDeed PlaneCase [.learnsUpfSupport]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩, ⟨"23.501", "5.8.2.16"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfLearnsWhatTheUpfSupports.table = true
  demands x := x.done = true
  respected := ⟨.learnsUpfSupport, [.configuredForUpfAddresses], true⟩
  broken := ⟨.learnsUpfSupport, [.configuredForUpfAddresses], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfLearnsWhatTheUpfSupports.watch : Watch smfLearnsWhatTheUpfSupports where read := planeConducts [.learnsUpfSupport]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def addressIsReleasedWithTheSession.table : List (Line PlaneDeed PlaneCase) := [(.releasesTheAddress, [.sessionReleased], [])]
/-- The SMF releases the address or prefix when the PDU session is released. -/
abbrev addressIsReleasedWithTheSession : Rule (Conduct PlaneDeed PlaneCase [.releasesTheAddress]) where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called addressIsReleasedWithTheSession.table = true
  demands x := x.done = true
  respected := ⟨.releasesTheAddress, [.sessionReleased], true⟩
  broken := ⟨.releasesTheAddress, [.sessionReleased], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressIsReleasedWithTheSession.watch : Watch addressIsReleasedWithTheSession where read := planeConducts [.releasesTheAddress]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sourcePrefixFollowsTheRules.table : List (Line PlaneDeed PlaneCase) := [(.choosesSourceByRoutingRules, [.multiHomedSession], [])]
/-- In an IPv6 multi-homed PDU session, the UE selects the source prefix by the multi-homed routing rules that it has. -/
abbrev sourcePrefixFollowsTheRules : Rule (Conduct PlaneDeed PlaneCase [.choosesSourceByRoutingRules]) where
  sources := [⟨"23.501", "5.8.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called sourcePrefixFollowsTheRules.table = true
  demands x := x.done = true
  respected := ⟨.choosesSourceByRoutingRules, [.multiHomedSession], true⟩
  broken := ⟨.choosesSourceByRoutingRules, [.multiHomedSession], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourcePrefixFollowsTheRules.watch : Watch sourcePrefixFollowsTheRules where read := planeConducts [.choosesSourceByRoutingRules]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def receivedRulesComeFirst.table : List (Line PlaneDeed PlaneCase) := [(.prefersPreconfiguredRule, [.multiHomedSession, .bothRulesApply], [])]
/-- A pre-configured routing rule does not prevail over one received from the network. -/
abbrev receivedRulesComeFirst : Rule (Conduct PlaneDeed PlaneCase [.prefersPreconfiguredRule]) where
  sources := [⟨"23.501", "5.8.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called receivedRulesComeFirst.table = true
  demands x := x.done = false
  respected := ⟨.prefersPreconfiguredRule, [.multiHomedSession, .bothRulesApply], false⟩
  broken := ⟨.prefersPreconfiguredRule, [.multiHomedSession, .bothRulesApply], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedRulesComeFirst.watch : Watch receivedRulesComeFirst where read := planeConducts [.prefersPreconfiguredRule]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayMakeRoutingRules.table : List (Line PlaneDeed PlaneCase) := [(.generatesRoutingRules, [.multiHomedSession], []), (.sendsRoutingRules, [.multiHomedSession], [])]
/-- The SMF may generate multi-homed routing rules for the UE, and may send them in Router Advertisements at any time while the PDU session lasts. -/
abbrev smfMayMakeRoutingRules : Rule (Conduct PlaneDeed PlaneCase [.generatesRoutingRules, .sendsRoutingRules]) where
  sources := [⟨"23.501", "5.8.2.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayMakeRoutingRules.table = true
  demands x := x.done = true
  respected := ⟨.generatesRoutingRules, [.multiHomedSession], true⟩
  broken := ⟨.generatesRoutingRules, [.multiHomedSession], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayMakeRoutingRules.watch : Watch smfMayMakeRoutingRules where read := planeConducts [.generatesRoutingRules, .sendsRoutingRules]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def routingRulesFollowThePccRules.table : List (Line PlaneDeed PlaneCase) := [(.generatesRulesFromSdfTemplates, [.dynamicPolicy, .makingRoutingRules], []), (.sendsRulesThroughTheUpf, [.sendingRoutingRules], [])]
/-- With dynamic PCC, the SMF makes the routing rules for a source prefix from the SDF templates of the PCC rules with the DNAI of this prefix. The messages with the rules go through the UPF. -/
abbrev routingRulesFollowThePccRules : Rule (Conduct PlaneDeed PlaneCase [.generatesRulesFromSdfTemplates, .sendsRulesThroughTheUpf]) where
  sources := [⟨"23.501", "5.8.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called routingRulesFollowThePccRules.table = true
  demands x := x.done = true
  respected := ⟨.generatesRulesFromSdfTemplates, [.dynamicPolicy, .makingRoutingRules], true⟩
  broken := ⟨.generatesRulesFromSdfTemplates, [.dynamicPolicy, .makingRoutingRules], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingRulesFollowThePccRules.watch : Watch routingRulesFollowThePccRules where read := planeConducts [.generatesRulesFromSdfTemplates, .sendsRulesThroughTheUpf]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def advertisedPrefixIsTheUes.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.routerAdvertisement, [.statelessAutoconfiguration], [], [.copies .ipv6Prefix .allocatedPrefix, .avoids .ipv6Prefix .otherPrefixes])]
/-- A Router Advertisement has the prefix allocated to the PDU session, which no other UE has. -/
abbrev advertisedPrefixIsTheUes : Rule (Writing PlaneMessage PlaneItem PlaneCase [.routerAdvertisement]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called advertisedPrefixIsTheUes.table = true ∧ x.sent = true
  demands x := x.fits advertisedPrefixIsTheUes.table = true
  respected := ⟨.routerAdvertisement, [.statelessAutoconfiguration], [(.allocatedPrefix, [33]), (.otherPrefixes, [5037])], [(.ipv6Prefix, [33])], true⟩
  broken := ⟨.routerAdvertisement, [.statelessAutoconfiguration], [(.allocatedPrefix, [33]), (.otherPrefixes, [5037])], [(.ipv6Prefix, [34])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def advertisedPrefixIsTheUes.watch : Watch advertisedPrefixIsTheUes where read := planeWritings [.routerAdvertisement]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ueBuildsItsAddress.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.fullAddress, [.statelessAutoconfiguration, .advertisementReceived], [], [.copies .ipv6Prefix .advertisedPrefix])]
/-- After a Router Advertisement, the UE builds a full IPv6 address with the prefix in it. -/
abbrev ueBuildsItsAddress : Rule (Writing PlaneMessage PlaneItem PlaneCase [.fullAddress]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called ueBuildsItsAddress.table = true
  demands x := x.sent = true ∧ x.fits ueBuildsItsAddress.table = true
  respected := ⟨.fullAddress, [.statelessAutoconfiguration, .advertisementReceived], [(.advertisedPrefix, [33])], [(.ipv6Prefix, [33])], true⟩
  broken := ⟨.fullAddress, [.statelessAutoconfiguration, .advertisementReceived], [(.advertisedPrefix, [33])], [(.ipv6Prefix, [34])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueBuildsItsAddress.watch : Watch ueBuildsItsAddress where read := planeWritings [.fullAddress]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def linkLocalAddressesDiffer.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.identifierForUe, [.statelessAutoconfiguration, .firstPrefixOfSession], [], [.avoids .interfaceId .networkInterfaceIds])]
/-- The interface identifier that the SMF gives the UE is neither that of the UPF nor its own, so that the link-local addresses do not collide. -/
abbrev linkLocalAddressesDiffer : Rule (Writing PlaneMessage PlaneItem PlaneCase [.identifierForUe]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called linkLocalAddressesDiffer.table = true ∧ x.sent = true
  demands x := x.fits linkLocalAddressesDiffer.table = true
  respected := ⟨.identifierForUe, [.statelessAutoconfiguration, .firstPrefixOfSession], [(.networkInterfaceIds, [5045])], [(.interfaceId, [41])], true⟩
  broken := ⟨.identifierForUe, [.statelessAutoconfiguration, .firstPrefixOfSession], [(.networkInterfaceIds, [5045])], [(.interfaceId, [5045])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def linkLocalAddressesDiffer.watch : Watch linkLocalAddressesDiffer where read := planeWritings [.identifierForUe]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ueUsesTheGivenIdentifier.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.linkLocalAddress, [.identifierGiven], [], [.copies .interfaceId .givenInterfaceId])]
/-- The link-local address of the UE has the interface identifier that the SMF gave. -/
abbrev ueUsesTheGivenIdentifier : Rule (Writing PlaneMessage PlaneItem PlaneCase [.linkLocalAddress]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called ueUsesTheGivenIdentifier.table = true ∧ x.sent = true
  demands x := x.fits ueUsesTheGivenIdentifier.table = true
  respected := ⟨.linkLocalAddress, [.identifierGiven], [(.givenInterfaceId, [41])], [(.interfaceId, [41])], true⟩
  broken := ⟨.linkLocalAddress, [.identifierGiven], [(.givenInterfaceId, [41])], [(.interfaceId, [42])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueUsesTheGivenIdentifier.watch : Watch ueUsesTheGivenIdentifier where read := planeWritings [.linkLocalAddress]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def prefixIsRecordedWithItsUe.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.prefixRecord, [.prefixAllocated], [], [.copies .supi .supiOfUe, .copies .ipv6Prefix .allocatedPrefix])]
/-- The SMF records the prefix allocated with the SUPI of its UE. -/
abbrev prefixIsRecordedWithItsUe : Rule (Writing PlaneMessage PlaneItem PlaneCase [.prefixRecord]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called prefixIsRecordedWithItsUe.table = true
  demands x := x.sent = true ∧ x.fits prefixIsRecordedWithItsUe.table = true
  respected := ⟨.prefixRecord, [.prefixAllocated], [(.supiOfUe, [47]), (.allocatedPrefix, [33])], [(.supi, [47]), (.ipv6Prefix, [33])], true⟩
  broken := ⟨.prefixRecord, [.prefixAllocated], [(.supiOfUe, [47]), (.allocatedPrefix, [33])], [(.supi, [48]), (.ipv6Prefix, [33])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixIsRecordedWithItsUe.watch : Watch prefixIsRecordedWithItsUe where read := planeWritings [.prefixRecord]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ipv6MessagesHaveTheirPath.table : List (Line PlaneDeed PlaneCase) := [(.sendsIpv6MessagesOverUpf, [.ipv6MessageExchanged], [.controlPlaneCiot]), (.sendsIpv6MessagesOverAmf, [.ipv6MessageExchanged, .controlPlaneCiot, .afterEstablishment], [])]
/-- The solicitations and advertisements between the SMF and the UE go through the UPF; with the Control Plane CIoT 5GS Optimisation, after the establishment, they go through the AMF. -/
abbrev ipv6MessagesHaveTheirPath : Rule (Conduct PlaneDeed PlaneCase [.sendsIpv6MessagesOverUpf, .sendsIpv6MessagesOverAmf]) where
  sources := [⟨"23.501", "5.8.2.2.3"⟩]
  strength := .must
  actors := ["SMF", "UPF", "AMF"]
  applies x := x.called ipv6MessagesHaveTheirPath.table = true
  demands x := x.done = true
  respected := ⟨.sendsIpv6MessagesOverUpf, [.ipv6MessageExchanged], true⟩
  broken := ⟨.sendsIpv6MessagesOverUpf, [.ipv6MessageExchanged], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipv6MessagesHaveTheirPath.watch : Watch ipv6MessagesHaveTheirPath where read := planeConducts [.sendsIpv6MessagesOverUpf, .sendsIpv6MessagesOverAmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def prefixDelegationRunsSo.table : List (Line PlaneDeed PlaneCase) := [(.takesDefaultFromTheShorter, [.shorterPrefixAssigned], []), (.servesPrefixDelegation, [.solicitReceived], [])]
/-- With a prefix shorter than /64, the default /64 comes out of it. The SMF is the DHCP server and Delegating Router for the Solicit of the UE. -/
abbrev prefixDelegationRunsSo : Rule (Conduct PlaneDeed PlaneCase [.takesDefaultFromTheShorter, .servesPrefixDelegation]) where
  sources := [⟨"23.501", "5.8.2.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called prefixDelegationRunsSo.table = true
  demands x := x.done = true
  respected := ⟨.takesDefaultFromTheShorter, [.shorterPrefixAssigned], true⟩
  broken := ⟨.takesDefaultFromTheShorter, [.shorterPrefixAssigned], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixDelegationRunsSo.watch : Watch prefixDelegationRunsSo where read := planeConducts [.takesDefaultFromTheShorter, .servesPrefixDelegation]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def delegatedPrefixesAreOthers.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.delegatedSpace, [.delegating], [.exclusionUsed], [.avoids .delegatedPrefixes .allocatedPrefix])]
/-- The prefix of the PDU session is not among those delegated, unless the delegation excludes it with OPTION_PD_EXCLUDE. -/
abbrev delegatedPrefixesAreOthers : Rule (Writing PlaneMessage PlaneItem PlaneCase [.delegatedSpace]) where
  sources := [⟨"23.501", "5.8.2.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called delegatedPrefixesAreOthers.table = true ∧ x.sent = true
  demands x := x.fits delegatedPrefixesAreOthers.table = true
  respected := ⟨.delegatedSpace, [.delegating], [(.allocatedPrefix, [5035])], [(.delegatedPrefixes, [51])], true⟩
  broken := ⟨.delegatedSpace, [.delegating], [(.allocatedPrefix, [5035])], [(.delegatedPrefixes, [5035])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegatedPrefixesAreOthers.watch : Watch delegatedPrefixesAreOthers where read := planeWritings [.delegatedSpace]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def delegationWaitsForAutoconfiguration.table : List (Line PlaneDeed PlaneCase) := [(.solicitsMorePrefixes, [.autoconfigurationNotDone], [])]
/-- The UE does not ask for more prefixes before it has completed the stateless autoconfiguration. -/
abbrev delegationWaitsForAutoconfiguration : Rule (Conduct PlaneDeed PlaneCase [.solicitsMorePrefixes]) where
  sources := [⟨"23.501", "5.8.2.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.called delegationWaitsForAutoconfiguration.table = true
  demands x := x.done = false
  respected := ⟨.solicitsMorePrefixes, [.autoconfigurationNotDone], false⟩
  broken := ⟨.solicitsMorePrefixes, [.autoconfigurationNotDone], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegationWaitsForAutoconfiguration.watch : Watch delegationWaitsForAutoconfiguration where read := planeConducts [.solicitsMorePrefixes]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def eachIaPdIsAnswered.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.dhcpv6Reply, [.solicitReceived], [], [.covers .iaPdAnswered .iaPdSent])]
/-- The DHCPv6 Reply has at least one prefix for each IA_PD option of the Solicit. -/
abbrev eachIaPdIsAnswered : Rule (Writing PlaneMessage PlaneItem PlaneCase [.dhcpv6Reply]) where
  sources := [⟨"23.501", "5.8.2.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called eachIaPdIsAnswered.table = true ∧ x.sent = true
  demands x := x.fits eachIaPdIsAnswered.table = true
  respected := ⟨.dhcpv6Reply, [.solicitReceived], [(.iaPdSent, [53, 1053])], [(.iaPdAnswered, [53, 1053])], true⟩
  broken := ⟨.dhcpv6Reply, [.solicitReceived], [(.iaPdSent, [53, 1053])], [(.iaPdAnswered, [53, 1054])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachIaPdIsAnswered.watch : Watch eachIaPdIsAnswered where read := planeWritings [.dhcpv6Reply]

end FiveG.UserPlane
