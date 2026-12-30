import FiveG.Nas.Session.Qos
import FiveG.Nas.Subjects

/-! The subjects of quality of service of a PDU session: signalled and derived QoS rules, QoS flow descriptions, session-AMBR, UL packet matching, reflective QoS and the MA PDU session (24.501 6.2.5). -/
namespace FiveG.Nas

def smQos1aScenario : List Event :=
  story 1000 "Q0ar0x0" (know [isNetwork, ipOrEthernet, ruleIsDefault, ruleHas noFilter] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 1100 "Q0ar0x1" (know [isNetwork, ipOrEthernet, ruleHas noFilter] ++ lack [ruleIsDefault] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 2000 "Q0ar1x0" (know [isNetwork, ruleIsDefault, ruleHas matchAllUl] ++ on providesQosRule [setsSm "precedence of the default QoS rule" "the highest precedence value"] ++ ends)
  ++   story 2100 "Q0ar1x1" (know [isNetwork, ruleIsDefault, ruleHas matchAllBoth] ++ on providesQosRule [setsSm "precedence of the default QoS rule" "the highest precedence value"] ++ ends)
  ++   story 3000 "Q0ar2x0" (know [isNetwork, ipOrEthernet, ruleIsDefault, ruleHas matchAllUl, ruleHas matchAllBoth] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 3100 "Q0ar2x1" (know [isNetwork, ipOrEthernet, ruleIsDefault, ruleHas matchAllUl, ruleHas otherUlFilter] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 3200 "Q0ar2x2" (know [isNetwork, ipOrEthernet, ruleIsDefault, ruleHas matchAllUl, ruleHas otherBothFilter] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 3300 "Q0ar2x3" (know [isNetwork, ipOrEthernet, ruleIsDefault, ruleHas matchAllBoth, ruleHas otherUlFilter] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 3400 "Q0ar2x4" (know [isNetwork, ipOrEthernet, ruleIsDefault, ruleHas matchAllBoth, ruleHas otherBothFilter] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 4000 "Q0ar3x0" (know [isNetwork, ipOrEthernet, ruleHas matchAllUl] ++ lack [ruleIsDefault] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 4100 "Q0ar3x1" (know [isNetwork, ipOrEthernet, ruleHas matchAllBoth] ++ lack [ruleIsDefault] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 5000 "Q0ar4x0" (know [isNetwork, sessionType "Unstructured", newRule, withOtherRule] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 5100 "Q0ar4x1" (know [isNetwork, sessionType "Unstructured", ruleHas matchAllUl] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 5200 "Q0ar4x2" (know [isNetwork, sessionType "Unstructured", ruleHas matchAllBoth] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 5300 "Q0ar4x3" (know [isNetwork, sessionType "Unstructured", ruleHas otherUlFilter] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 5400 "Q0ar4x4" (know [isNetwork, sessionType "Unstructured", ruleHas otherBothFilter] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 5500 "Q0ar4x5" (know [isNetwork, sessionType "Unstructured", ruleHas anyFilter] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 6000 "Q0ar5x0" (know [isNetwork, ueInNbN1, newRule] ++ lack [ruleIsDefault] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 7000 "Q0ar6x0" (know [isNetwork, newRule, ruleHas qriOfAnother] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 8000 "Q0ar7x0" (know [isNetwork, newRule, ruleIsDefault, otherDefaultRule] ++ on providesQosRule [] [provides] ++ ends)
  ++   story 9000 "Q0ar8x0" (know [isNetwork] ++ on acceptsSession [providesDefaultRule] ++ ends)
  ++   story 10000 "Q0ar9x0" (know [isUe] ++ on requestsQosRule [] [precedence70to99] ++ ends)

def smQos1aSubject : Subject where
  title := "5GSM: quality of service, part 1"
  members := [⟨filtersNeverEmpty.watch⟩, ⟨matchAllMeansLastPrecedence.watch⟩, ⟨oneUplinkChoiceInDefault.watch⟩, ⟨noMatchAllInOtherRules.watch⟩, ⟨unstructuredHasOneEmptyRule.watch⟩, ⟨onlyDefaultRuleInNbN1.watch⟩, ⟨qrisAreUnique.watch⟩, ⟨oneDefaultRule.watch⟩, ⟨defaultRuleAtEstablishment.watch⟩, ⟨precedenceOfRequestedRule.watch⟩]
  scenario := smQos1aScenario
  together := Or.inr (by decide +kernel)

def smQos1bScenario : List Event :=
  story 1000 "Q0br0x0" (know [isNetwork, (sessionOn .gpp).of (session 5), (keptActive).of (session 5), (hasNonDefaultRules).of (session 5)] ++ on movesIntoNbN1 [(deletesNonDefaultByModification).of (session 5)] ++ ends)
  ++   story 2000 "Q0br1x0" (know [isNetwork, gbrFlow] ++ on providesFlowDescription [includesGbrRates] ++ ends)
  ++   story 3000 "Q0br2x0" (know [isNetwork, qfiNot5qi] ++ on providesFlowDescription [includes5qi] ++ ends)
  ++   story 4000 "Q0br3x0" (know [isNetwork] ++ lack [mappableToBearer] ++ on providesFlowDescription [] [includesEbi] ++ ends)
  ++   story 5000 "Q0br4x0" (know [isNetwork, mappableToBearer] ++ on providesFlowDescription [includesEbi] ++ ends)
  ++   story 6000 "Q0br5x0" (know [isUe, standard5qi] ++ on usesGbrFlow [windowOf5qi] ++ ends)
  ++   story 6100 "Q0br5x1" (know [isUe] ++ lack [standard5qi] ++ on usesGbrFlow [twoSecondWindow] ++ ends)
  ++   story 7000 "Q0br6x0" (know [isUe] ++ on enforcesAmbr [twoSecondWindow] ++ ends)
  ++   story 8000 "Q0br7x0" (know [isUe, ipOrEthernet] ++ on getsUplinkPacket [matchesByPrecedence] ++ ends)
  ++   story 9000 "Q0br8x0" (know [isUe, sessionType "Unstructured"] ++ on getsUplinkPacket [qfiOfDefaultRule] ++ ends)
  ++   story 10000 "Q0br9x0" (know [isUe, packetMatched] ++ on getsUplinkPacket [passesQfi] ++ ends)

def smQos1bSubject : Subject where
  title := "5GSM: quality of service, part 2"
  members := [⟨nbN1KeepsDefaultRuleOnly.watch⟩, ⟨gbrFlowRates.watch⟩, ⟨fiveQiWhenNotQfi.watch⟩, ⟨ebiOnlyWhenMappable.watch⟩, ⟨mayGiveEbi.watch⟩, ⟨averagingWindowOfGbr.watch⟩, ⟨ambrWindowOfTwoSeconds.watch⟩, ⟨matchesRulesByPrecedence.watch⟩, ⟨unstructuredUsesDefaultQfi.watch⟩, ⟨passesQfiDown.watch⟩]
  scenario := smQos1bScenario
  together := Or.inr (by decide +kernel)

def smQos1cScenario : List Event :=
  story 1000 "Q0cr0x0" (know [isUe, ipOrEthernet] ++ lack [packetMatched] ++ on getsUplinkPacket [discardsPacket] ++ ends)
  ++   story 2000 "Q0cr1x0" (know [isUe, packetMatched] ++ on getsUplinkPacket [] [discardsPacket] ++ ends)
  ++   story 3000 "Q0cr2x0" (know [isUe, indicatedRqos] ++ on revokesRqos [requestsRqosRevocation] ++ ends)
  ++   story 4000 "Q0cr3x0" (know [isUe] ++ lack [indicatedRqos] ++ on revokesRqos [] [requestsRqosRevocation] ++ ends)
  ++   story 5000 "Q0cr4x0" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "TCP"] ++ on derivesFilter [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"] ++ ends)
  ++   story 5100 "Q0cr4x1" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "TCP"] ++ on derivesFilter [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"] ++ ends)
  ++   story 5200 "Q0cr4x2" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "UDP"] ++ on derivesFilter [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"] ++ ends)
  ++   story 5300 "Q0cr4x3" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "UDP"] ++ on derivesFilter [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"] ++ ends)
  ++   story 5400 "Q0cr4x4" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "ESP", ulSaExists] ++ on derivesFilter [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"] ++ ends)
  ++   story 5500 "Q0cr4x5" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "ESP", ulSaExists] ++ on derivesFilter [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"] ++ ends)
  ++   story 6000 "Q0cr5x0" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "TCP"] ++ on derivesFilter [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"] ++ ends)
  ++   story 6100 "Q0cr5x1" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "TCP"] ++ on derivesFilter [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"] ++ ends)
  ++   story 6200 "Q0cr5x2" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "UDP"] ++ on derivesFilter [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"] ++ ends)
  ++   story 6300 "Q0cr5x3" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "UDP"] ++ on derivesFilter [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"] ++ ends)
  ++   story 6400 "Q0cr5x4" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "ESP", ulSaExists] ++ on derivesFilter [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"] ++ ends)
  ++   story 6500 "Q0cr5x5" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "ESP", ulSaExists] ++ on derivesFilter [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"] ++ ends)
  ++   story 7000 "Q0cr6x0" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "TCP"] ++ on derivesFilter [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 7100 "Q0cr6x1" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "TCP"] ++ on derivesFilter [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 7200 "Q0cr6x2" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "UDP"] ++ on derivesFilter [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 7300 "Q0cr6x3" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "UDP"] ++ on derivesFilter [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 7400 "Q0cr6x4" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "TCP"] ++ on derivesFilter [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 7500 "Q0cr6x5" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "TCP"] ++ on derivesFilter [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 7600 "Q0cr6x6" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "UDP"] ++ on derivesFilter [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 7700 "Q0cr6x7" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "UDP"] ++ on derivesFilter [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 8000 "Q0cr7x0" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4"] ++ lack [dlPacket "TCP", dlPacket "UDP"] ++ on derivesFilter [] [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 8100 "Q0cr7x1" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4"] ++ lack [dlPacket "TCP", dlPacket "UDP"] ++ on derivesFilter [] [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 8200 "Q0cr7x2" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6"] ++ lack [dlPacket "TCP", dlPacket "UDP"] ++ on derivesFilter [] [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 8300 "Q0cr7x3" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6"] ++ lack [dlPacket "TCP", dlPacket "UDP"] ++ on derivesFilter [] [filterGets "single local port from the destination port", filterGets "single remote port from the source port"] ++ ends)
  ++   story 9000 "Q0cr8x0" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "ESP", ulSaExists, spiKnown] ++ on derivesFilter [filterGets "SPI of the uplink IPsec SA of the downlink one"] ++ ends)
  ++   story 9100 "Q0cr8x1" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "ESP", ulSaExists, spiKnown] ++ on derivesFilter [filterGets "SPI of the uplink IPsec SA of the downlink one"] ++ ends)
  ++   story 9200 "Q0cr8x2" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "ESP", ulSaExists, spiKnown] ++ on derivesFilter [filterGets "SPI of the uplink IPsec SA of the downlink one"] ++ ends)
  ++   story 9300 "Q0cr8x3" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "ESP", ulSaExists, spiKnown] ++ on derivesFilter [filterGets "SPI of the uplink IPsec SA of the downlink one"] ++ ends)
  ++   story 9400 "Q0cr8x4" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "UDP", dlPacket "a UDP-encapsulated ESP header", ulSaExists, spiKnown] ++ on derivesFilter [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"] ++ ends)
  ++   story 9500 "Q0cr8x5" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "UDP", dlPacket "a UDP-encapsulated ESP header", ulSaExists, spiKnown] ++ on derivesFilter [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"] ++ ends)
  ++   story 9600 "Q0cr8x6" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "UDP", dlPacket "a UDP-encapsulated ESP header", ulSaExists, spiKnown] ++ on derivesFilter [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"] ++ ends)
  ++   story 9700 "Q0cr8x7" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "UDP", dlPacket "a UDP-encapsulated ESP header", ulSaExists, spiKnown] ++ on derivesFilter [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"] ++ ends)
  ++   story 10000 "Q0cr9x0" (know [isUe, ipOrEthernet] ++ lack [spiKnown] ++ on derivesFilter [] [filterGets "SPI of the uplink IPsec SA of the downlink one", filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"] ++ ends)
  ++   story 10100 "Q0cr9x1" (know [isUe, ipOrEthernet] ++ lack [ulSaExists] ++ on derivesFilter [] [filterGets "SPI of the uplink IPsec SA of the downlink one", filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"] ++ ends)
  ++   story 10200 "Q0cr9x2" (know [isUe, ipOrEthernet] ++ lack [dlPacket "ESP"] ++ on derivesFilter [] [filterGets "SPI of the uplink IPsec SA of the downlink one"] ++ ends)
  ++   story 10300 "Q0cr9x3" (know [isUe, ipOrEthernet] ++ lack [dlPacket "UDP"] ++ on derivesFilter [] [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"] ++ ends)
  ++   story 10400 "Q0cr9x4" (know [isUe, ipOrEthernet] ++ lack [dlPacket "a UDP-encapsulated ESP header"] ++ on derivesFilter [] [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"] ++ ends)

def smQos1cSubject : Subject where
  title := "5GSM: quality of service, part 3"
  members := [⟨discardsUnmatched.watch⟩, ⟨keepsMatched.watch⟩, ⟨mayRevokeReflectiveQos.watch⟩, ⟨noRevocationWithoutSupport.watch⟩, ⟨derivesIpv4Filter.watch⟩, ⟨derivesIpv6Filter.watch⟩, ⟨derivesPorts.watch⟩, ⟨noPortsOtherwise.watch⟩, ⟨derivesSpi.watch⟩, ⟨noSpiOtherwise.watch⟩]
  scenario := smQos1cScenario
  together := Or.inr (by decide +kernel)

def smQos1dScenario : List Event :=
  story 1000 "Q0dr0x0" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4"] ++ lack [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", dlPacket "ESP"] ++ on derivesFilter [] [derivesUlFilter] ++ ends)
  ++   story 1100 "Q0dr0x1" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4"] ++ lack [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", dlPacket "ESP"] ++ on derivesFilter [] [derivesUlFilter] ++ ends)
  ++   story 1200 "Q0dr0x2" (know [isUe, ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "ESP"] ++ lack [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", ulSaExists] ++ on derivesFilter [] [derivesUlFilter] ++ ends)
  ++   story 1300 "Q0dr0x3" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "ESP"] ++ lack [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", ulSaExists] ++ on derivesFilter [] [derivesUlFilter] ++ ends)
  ++   story 1400 "Q0dr0x4" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6"] ++ lack [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", dlPacket "ESP"] ++ on derivesFilter [] [derivesUlFilter] ++ ends)
  ++   story 1500 "Q0dr0x5" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6"] ++ lack [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", dlPacket "ESP"] ++ on derivesFilter [] [derivesUlFilter] ++ ends)
  ++   story 1600 "Q0dr0x6" (know [isUe, ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "ESP"] ++ lack [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", ulSaExists] ++ on derivesFilter [] [derivesUlFilter] ++ ends)
  ++   story 1700 "Q0dr0x7" (know [isUe, ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "ESP"] ++ lack [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", ulSaExists] ++ on derivesFilter [] [derivesUlFilter] ++ ends)
  ++   story 1800 "Q0dr0x8" (know [isUe] ++ lack [ipOrEthernet] ++ on derivesFilter [] [derivesUlFilter] ++ ends)
  ++   story 2000 "Q0dr1x0" (know [isUe, ipOrEthernet, sessionType "Ethernet"] ++ on derivesFilter [derivesUlFilter, filterGets "destination MAC address from the source MAC address", filterGets "source MAC address from the destination MAC address"] ++ ends)
  ++   story 2100 "Q0dr1x1" (know [isUe, ipOrEthernet, sessionType "Ethernet", dlPacket "a C-TAG"] ++ on derivesFilter [filterGets "VID and PCP/DEI of the outermost C-TAG"] ++ ends)
  ++   story 2200 "Q0dr1x2" (know [isUe, ipOrEthernet, sessionType "Ethernet", dlPacket "an S-TAG"] ++ on derivesFilter [filterGets "VID and PCP/DEI of the outermost S-TAG"] ++ ends)
  ++   story 2300 "Q0dr1x3" (know [isUe, ipOrEthernet, sessionType "Ethernet", dlPacket "an Ethertype of 1536 or above"] ++ on derivesFilter [filterGets "Ethertype"] ++ ends)
  ++   story 2400 "Q0dr1x4" (know [isUe, ipOrEthernet, sessionType "Ethernet", dlPacket "IPv4 data in its Ethernet frame"] ++ on derivesFilter [filterGets "IP components as for an IPv4 packet"] ++ ends)
  ++   story 2500 "Q0dr1x5" (know [isUe, ipOrEthernet, sessionType "Ethernet", dlPacket "IPv6 data in its Ethernet frame"] ++ on derivesFilter [filterGets "IP components as for an IPv6 packet"] ++ ends)
  ++   story 3000 "Q0dr2x0" (know [isUe, ipOrEthernet, sessionType "Ethernet"] ++ lack [dlPacket "a C-TAG"] ++ on derivesFilter [] [filterGets "VID and PCP/DEI of the outermost C-TAG"] ++ ends)
  ++   story 3100 "Q0dr2x1" (know [isUe, ipOrEthernet, sessionType "Ethernet"] ++ lack [dlPacket "an S-TAG"] ++ on derivesFilter [] [filterGets "VID and PCP/DEI of the outermost S-TAG"] ++ ends)
  ++   story 3200 "Q0dr2x2" (know [isUe, ipOrEthernet, sessionType "Ethernet"] ++ lack [dlPacket "an Ethertype of 1536 or above"] ++ on derivesFilter [] [filterGets "Ethertype"] ++ ends)
  ++   story 3300 "Q0dr2x3" (know [isUe, ipOrEthernet, sessionType "Ethernet"] ++ lack [dlPacket "IPv4 data in its Ethernet frame"] ++ on derivesFilter [] [filterGets "IP components as for an IPv4 packet"] ++ ends)
  ++   story 3400 "Q0dr2x4" (know [isUe, ipOrEthernet, sessionType "Ethernet"] ++ lack [dlPacket "IPv6 data in its Ethernet frame"] ++ on derivesFilter [] [filterGets "IP components as for an IPv6 packet"] ++ ends)
  ++   story 4000 "Q0dr3x0" (know [isUe, supportsRqos, ipOrEthernet, filterDerivable] ++ lack [sameDerivedRule, controlPlaneOnly, nbN1] ++ on getsRqiPacket [createsDerivedRule, derivedRuleGets "the QFI received", derivedRuleGets "precedence 80", derivedRuleGets "the derived packet filter for UL direction"] ++ ends)
  ++   story 5000 "Q0dr4x0" (know [isUe, supportsRqos, ipOrEthernet, filterDerivable, rqTimerReceived] ++ lack [controlPlaneOnly, nbN1] ++ on getsRqiPacket [startsAsReceived t3583] ++ ends)
  ++   story 5100 "Q0dr4x1" (know [isUe, supportsRqos, ipOrEthernet, filterDerivable] ++ lack [rqTimerReceived, controlPlaneOnly, nbN1] ++ on getsRqiPacket [startsWithDefault t3583] ++ ends)
  ++   story 6000 "Q0dr5x0" (know [isUe, supportsRqos, ipOrEthernet, filterDerivable, sameDerivedRule, qfiChanged] ++ lack [controlPlaneOnly, nbN1] ++ on getsRqiPacket [replacesQfi] ++ ends)
  ++   story 7000 "Q0dr6x0" (know [isUe, sameDerivedRule] ++ on getsRqiPacket [] [createsDerivedRule] ++ ends)
  ++   story 8000 "Q0dr7x0" (know [isUe] ++ lack [ipOrEthernet] ++ on getsRqiPacket [] [createsDerivedRule] ++ ends)
  ++   story 8100 "Q0dr7x1" (know [isUe, controlPlaneOnly] ++ on getsRqiPacket [] [createsDerivedRule] ++ ends)
  ++   story 8200 "Q0dr7x2" (know [isUe, nbN1] ++ on getsRqiPacket [] [createsDerivedRule] ++ ends)
  ++   story 9000 "Q0dr8x0" (know [isUe, supportsRqos] ++ lack [filterDerivable] ++ on getsRqiPacket [ignoresRqi, handlesPacket] ++ ends)
  ++   story 10000 "Q0dr9x0" (know [isUe] ++ on (expires t3583) [removesDerivedRule] ++ ends)

def smQos1dSubject : Subject where
  title := "5GSM: quality of service, part 4"
  members := [⟨noFilterFromOtherIpPackets.watch⟩, ⟨derivesEthernetFilter.watch⟩, ⟨noEthernetComponentsOtherwise.watch⟩, ⟨createsDerivedRuleFromRqi.watch⟩, ⟨startsRuleTimer.watch⟩, ⟨replacesDerivedQfi.watch⟩, ⟨oneDerivedRulePerFilter.watch⟩, ⟨noReflectiveQosHere.watch⟩, ⟨ignoresRqiWithoutFilter.watch⟩, ⟨removesExpiredRule.watch⟩]
  scenario := smQos1dScenario
  together := Or.inr (by decide +kernel)

def smQos1eScenario : List Event :=
  story 1000 "Q0er0x0" (know [isUe] ++ on sessionReleased [removesDerivedRules] ++ ends)
  ++   story 2000 "Q0er1x0" (know [isUe, rqTimerOff] ++ on revocationAccepted [removesDerivedRules] ++ ends)
  ++   story 3000 "Q0er2x0" (know [isUe, (sessionOn .gpp).of (session 5), (keptActive).of (session 5)] ++ on changesToNbN1 [(removesDerivedRules).of (session 5)] ++ ends)
  ++   story 4000 "Q0er3x0" (know [isUe] ++ on removesDerivedRule [stops t3583] ++ ends)
  ++   story 5000 "Q0er4x0" (know [isUe] ++ on removesDerivedRules [stops t3583] ++ ends)
  ++   story 6000 "Q0er5x0" (know [isUe, maSession] ++ lack [pdnLeg] ++ on getsSessionQos [keepsOneSet] ++ ends)
  ++   story 6100 "Q0er5x1" (know [isUe, maSession] ++ lack [maOver .non] ++ on getsSessionQos [keepsOneSet] ++ ends)
  ++   story 7000 "Q0er6x0" (know [isUe, maSession, changeGiven] ++ on getsSessionQos [appliesChange] ++ ends)
  ++   story 8000 "Q0er7x0" (know [isUe, maSession, maOver .non, pdnLeg] ++ on getsSessionQos [keepsSetPerAccess] ++ ends)
  ++   story 9000 "Q0er8x0" (know [isNetwork, maSession] ++ lack [pdnLeg] ++ on givesSessionParameters [givesViaEitherAccess] ++ ends)
  ++   story 9100 "Q0er8x1" (know [isNetwork, maSession] ++ lack [maOver .non] ++ on givesSessionParameters [givesViaEitherAccess] ++ ends)

def smQos1eSubject : Subject where
  title := "5GSM: quality of service, part 5"
  members := [⟨removesRulesOfReleasedSession.watch⟩, ⟨removesRulesAfterRevocation.watch⟩, ⟨removesRulesInNbN1.watch⟩, ⟨stopsTimerOfRemovedRule.watch⟩, ⟨stopsTimersOfRemovedRules.watch⟩, ⟨oneQosSetInMaSession.watch⟩, ⟨changesQosOverEitherAccess.watch⟩, ⟨twoQosSetsWithPdnLeg.watch⟩, ⟨mayGiveQosOverEitherAccess.watch⟩]
  scenario := smQos1eScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
