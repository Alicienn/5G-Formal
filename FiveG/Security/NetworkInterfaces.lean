import FiveG.Security.Events

/-! Protection of the interfaces that are not service based: N2, N3, Xn, F1, E1, those of the core and between networks other than N32, and those to what is not 5G (33.501 9). IPsec stands for IPsec ESP with IKEv2 and certificates, as 9.1.2 has it. A `SEG` is a security gateway in front of a node.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## IPsec and IKEv2 (33.501 9.1) -/

def signallingMayUseNdsCases : List SecurityCase :=
  [{ who := ["NG-RAN", "W-AGF", "NF", "UPF", "SEG", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"], deeds := ["protects its integrity according to NDS/IP", "protects its confidentiality according to NDS/IP"] }]

/-- Signalling on these interfaces can have both its integrity and its confidentiality protected by NDS/IP. -/
abbrev signallingMayUseNds : Rule (SecurityStep "sends control plane signalling over an IP based interface of the 5GC or the 5G-AN") where
  sources := [⟨"33.501", "9.1.1"⟩]
  strength := .may
  actors := ["NG-RAN", "gNB", "ng-eNB", "W-AGF", "NF", "UPF", "SEG", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"]
  applies x := x.inCase signallingMayUseNdsCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "protects its integrity according to NDS/IP", done := true }
  broken := { roles := ["NG-RAN"], deed := "protects its integrity according to NDS/IP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signallingMayUseNds.watch : Watch signallingMayUseNds where read := onOccasion "sends control plane signalling over an IP based interface of the 5GC or the 5G-AN" signallingMayUseNdsCases

def ipsecFollowsItsProfilesCases : List SecurityCase :=
  [{ who := ["NG-RAN", "W-AGF", "NF", "UPF", "SEG", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"], deeds := ["implements ESP as in RFC 4303 with the profile of 33.210", "supports tunnel mode", "implements the certificate-based authentication of IKEv2 as in 33.310", "supports certificates of the profile of 33.310", "supports IKEv2 with the profile of 33.310"] }]

/-- ESP follows RFC 4303 in the profile of 33.210, with tunnel mode. IKEv2, its authentication and the certificates follow the profiles of 33.310. -/
abbrev ipsecFollowsItsProfiles : Rule (SecurityStep "implements IPsec for an interface") where
  sources := [⟨"33.501", "9.1.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB", "W-AGF", "NF", "UPF", "SEG", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"]
  applies x := x.inCase ipsecFollowsItsProfilesCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "implements ESP as in RFC 4303 with the profile of 33.210", done := true }
  broken := { roles := ["NG-RAN"], deed := "implements ESP as in RFC 4303 with the profile of 33.210", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipsecFollowsItsProfiles.watch : Watch ipsecFollowsItsProfiles where read := onOccasion "implements IPsec for an interface" ipsecFollowsItsProfilesCases

def transportModeIsOptionalCases : List SecurityCase :=
  [{ who := ["NG-RAN", "W-AGF", "NF", "UPF", "SEG", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"], deeds := ["supports transport mode"] }]

/-- Transport mode is optional. -/
abbrev transportModeIsOptional : Rule (SecurityStep "implements IPsec for an interface") where
  sources := [⟨"33.501", "9.1.2"⟩]
  strength := .may
  actors := ["NG-RAN", "gNB", "ng-eNB", "W-AGF", "NF", "UPF", "SEG", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"]
  applies x := x.inCase transportModeIsOptionalCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "supports transport mode", done := true }
  broken := { roles := ["NG-RAN"], deed := "supports transport mode", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportModeIsOptional.watch : Watch transportModeIsOptional where read := onOccasion "implements IPsec for an interface" transportModeIsOptionalCases

def trafficClassesHaveTheirSasCases : List SecurityCase :=
  [{ who := ["NG-RAN", "W-AGF", "NF", "UPF", "SEG", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"], deeds := ["establishes a distinct child SA for each traffic class"] }]

/-- Packets of different classes overtake each other, and the check against replay would drop some. So each class should have its own child SA, as in RFC 4301. -/
abbrev trafficClassesHaveTheirSas : Rule (SecurityStep "sends IPsec traffic with different DSCPs in the outer header under one IKE SA and with the same traffic selectors") where
  sources := [⟨"33.501", "9.1.3"⟩]
  strength := .should
  actors := ["NG-RAN", "gNB", "ng-eNB", "W-AGF", "NF", "UPF", "SEG", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"]
  applies x := x.inCase trafficClassesHaveTheirSasCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "establishes a distinct child SA for each traffic class", done := true }
  broken := { roles := ["NG-RAN"], deed := "establishes a distinct child SA for each traffic class", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficClassesHaveTheirSas.watch : Watch trafficClassesHaveTheirSas where read := onOccasion "sends IPsec traffic with different DSCPs in the outer header under one IKE SA and with the same traffic selectors" trafficClassesHaveTheirSasCases

/-! ## protection of each interface (33.501 9.2 to 9.4, 9.8 to 9.10) -/

def interfacesAreProtectedCases : List SecurityCase :=
  [{ who := ["NG-RAN", "W-AGF", "AMF"], so := ["it is control plane data over N2"], deeds := ["protects the integrity of the data", "protects the confidentiality of the data", "protects the data against replay"] },
   { who := ["NG-RAN", "W-AGF", "UPF"], so := ["it is user data over N3"], deeds := ["protects the integrity of the data", "protects the confidentiality of the data", "protects the data against replay"] },
   { who := ["NG-RAN"], so := ["it is control plane data or user data over Xn"], deeds := ["protects the integrity of the data", "protects the confidentiality of the data", "protects the data against replay"] },
   { who := ["NF", "UPF"], so := ["it goes over an interface internal to the 5GC, such as N4 or N9"], deeds := ["protects the integrity of the data", "protects the confidentiality of the data", "protects the data against replay"] },
   { who := ["NF", "UPF"], so := ["it goes over a roaming or interconnect interface between PLMNs other than N32"], deeds := ["protects the integrity of the data", "protects the confidentiality of the data", "protects the data against replay"] }]

/-- Integrity, confidentiality and protection against replay are due on N2, N3 and Xn, on the other interfaces within the core that are not service based, and between networks except on N32. -/
abbrev interfacesAreProtected : Rule (SecurityStep "sends data over an interface that is not service based") where
  sources := [⟨"33.501", "9.2"⟩, ⟨"33.501", "9.3"⟩, ⟨"33.501", "9.4"⟩, ⟨"33.501", "9.9"⟩, ⟨"33.501", "9.10"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB", "W-AGF", "AMF", "UPF", "NF"]
  applies x := x.inCase interfacesAreProtectedCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it is control plane data over N2", true)], deed := "protects the integrity of the data", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it is control plane data over N2", true)], deed := "protects the integrity of the data", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interfacesAreProtected.watch : Watch interfacesAreProtected where read := onOccasion "sends data over an interface that is not service based" interfacesAreProtectedCases

def radioNodesHaveIpsecCases : List SecurityCase :=
  [{ who := ["gNB", "ng-eNB"], deeds := ["implements IPsec for N2 with confidentiality, integrity and replay protection", "implements IPsec for N3 with confidentiality, integrity and replay protection", "implements IPsec for Xn with confidentiality, integrity and replay protection"] }]

/-- A gNB and an ng-eNB implement IPsec for N2, N3 and Xn. -/
abbrev radioNodesHaveIpsec : Rule (SecurityStep "declares the security that it has for its interfaces") where
  sources := [⟨"33.501", "9.2"⟩, ⟨"33.501", "9.3"⟩, ⟨"33.501", "9.4"⟩]
  strength := .must
  actors := ["gNB", "ng-eNB"]
  applies x := x.inCase radioNodesHaveIpsecCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "implements IPsec for N2 with confidentiality, integrity and replay protection", done := true }
  broken := { roles := ["gNB"], deed := "implements IPsec for N2 with confidentiality, integrity and replay protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def radioNodesHaveIpsec.watch : Watch radioNodesHaveIpsec where read := onOccasion "declares the security that it has for its interfaces" radioNodesHaveIpsecCases

def coreSideHasIpsecCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["has IPsec for N2, in the node or in a SEG"] },
   { who := ["UPF"], deeds := ["has IPsec for N3, in the node or in a SEG"] },
   { who := ["W-AGF"], deeds := ["has IPsec for N2, in the node or in a SEG", "has IPsec for N3, in the node or in a SEG"] },
   { who := ["NF", "UPF"], deeds := ["has IPsec for its other interfaces that are not service based, in the node or in a SEG"] }]

/-- On the side of the core, and of a wireline access, IPsec is there as well, in the node or in a security gateway in front of it: for N2, for N3, and for the other interfaces of the core and between networks except N32. -/
abbrev coreSideHasIpsec : Rule (SecurityStep "declares the security that it has for its interfaces") where
  sources := [⟨"33.501", "9.2"⟩, ⟨"33.501", "9.3"⟩, ⟨"33.501", "9.9"⟩, ⟨"33.501", "9.10"⟩]
  strength := .must
  actors := ["AMF", "UPF", "W-AGF", "NF"]
  applies x := x.inCase coreSideHasIpsecCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "has IPsec for N2, in the node or in a SEG", done := true }
  broken := { roles := ["AMF"], deed := "has IPsec for N2, in the node or in a SEG", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coreSideHasIpsec.watch : Watch coreSideHasIpsec where read := onOccasion "declares the security that it has for its interfaces" coreSideHasIpsecCases

def splitNodesHaveIpsecCases : List SecurityCase :=
  [{ who := ["gNB-CU", "gNB-DU"], no := ["the F1 interface is that of an IAB-node"], deeds := ["implements IPsec for F1-C with confidentiality, integrity and replay protection", "implements IPsec for F1-U with confidentiality, integrity and replay protection"] },
   { who := ["gNB-CU-CP", "gNB-CU-UP"], deeds := ["implements IPsec for E1 with confidentiality, integrity and replay protection"] }]

/-- The parts of a split gNB implement IPsec: the CU and the DU for both halves of F1, the control plane and the user plane of the CU for E1. -/
abbrev splitNodesHaveIpsec : Rule (SecurityStep "declares the security that it has for its interfaces") where
  sources := [⟨"33.501", "9.8.2"⟩, ⟨"33.501", "9.8.3"⟩]
  strength := .must
  actors := ["gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"]
  applies x := x.inCase splitNodesHaveIpsecCases
  demands x := x.done = true
  respected := { roles := ["gNB-CU"], facts := [("the F1 interface is that of an IAB-node", false)], deed := "implements IPsec for F1-C with confidentiality, integrity and replay protection", done := true }
  broken := { roles := ["gNB-CU"], facts := [("the F1 interface is that of an IAB-node", false)], deed := "implements IPsec for F1-C with confidentiality, integrity and replay protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitNodesHaveIpsec.watch : Watch splitNodesHaveIpsec where read := onOccasion "declares the security that it has for its interfaces" splitNodesHaveIpsecCases

def dtlsIsSupportedCases : List SecurityCase :=
  [{ who := ["NG-RAN", "AMF", "W-AGF"], deeds := ["supports DTLS as in RFC 6083 for N2"] },
   { who := ["NG-RAN"], deeds := ["supports DTLS as in RFC 6083 for Xn-C"] },
   { who := ["gNB-CU", "gNB-DU"], no := ["the F1 interface is that of an IAB-node"], deeds := ["supports DTLS as in RFC 6083 for F1-C"] },
   { who := ["gNB-CU-CP", "gNB-CU-UP"], deeds := ["supports DTLS as in RFC 6083 for E1"] }]

/-- Beside IPsec, the interfaces that carry signalling support DTLS over SCTP as in RFC 6083: N2, the control planes of Xn and F1, and E1. F1 of an IAB-node is in annex M. -/
abbrev dtlsIsSupported : Rule (SecurityStep "declares the security that it has for its interfaces") where
  sources := [⟨"33.501", "9.2"⟩, ⟨"33.501", "9.4"⟩, ⟨"33.501", "9.8.2"⟩, ⟨"33.501", "9.8.3"⟩, ⟨"33.501", "9.10"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB", "AMF", "W-AGF", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"]
  applies x := x.inCase dtlsIsSupportedCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "supports DTLS as in RFC 6083 for N2", done := true }
  broken := { roles := ["NG-RAN"], deed := "supports DTLS as in RFC 6083 for N2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dtlsIsSupported.watch : Watch dtlsIsSupported where read := onOccasion "declares the security that it has for its interfaces" dtlsIsSupportedCases

def dtlsGivesEachProtectionCases : List SecurityCase :=
  [{ who := ["NG-RAN", "AMF", "W-AGF", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"], deeds := ["authenticates the other end and is authenticated", "protects integrity, confidentiality and against replay", "follows the TLS profile of 6.2 of 33.210", "follows the certificate profile of 6.1.3a of 33.310", "uses the identities in the end entity certificates for authentication and policy checks"] }]

/-- DTLS authenticates both ends, and protects integrity, confidentiality and against replay. It follows the profiles of 33.210 for TLS and of 33.310 for certificates, and the identities in the certificates of the two ends serve for authentication and for the checks of policy. -/
abbrev dtlsGivesEachProtection : Rule (SecurityStep "protects N2, Xn-C, F1-C or E1 by DTLS") where
  sources := [⟨"33.501", "9.2"⟩, ⟨"33.501", "9.4"⟩, ⟨"33.501", "9.8.2"⟩, ⟨"33.501", "9.8.3"⟩, ⟨"33.501", "9.10"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB", "AMF", "W-AGF", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"]
  applies x := x.inCase dtlsGivesEachProtectionCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "authenticates the other end and is authenticated", done := true }
  broken := { roles := ["NG-RAN"], deed := "authenticates the other end and is authenticated", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dtlsGivesEachProtection.watch : Watch dtlsGivesEachProtection where read := onOccasion "protects N2, Xn-C, F1-C or E1 by DTLS" dtlsGivesEachProtectionCases

def interfaceEndsAuthenticateEachOtherCases : List SecurityCase :=
  [{ who := ["NG-RAN", "AMF", "W-AGF"], deeds := ["supports mutual authentication over N2 by DTLS or IKEv2"] },
   { who := ["NG-RAN"], deeds := ["supports mutual authentication over Xn by DTLS or IKEv2"] },
   { who := ["gNB-CU", "gNB-DU"], no := ["the F1 interface is that of an IAB-node"], deeds := ["supports mutual authentication over F1-C by DTLS or IKEv2"] },
   { who := ["gNB-CU-CP", "gNB-CU-UP"], deeds := ["supports mutual authentication over E1 by DTLS or IKEv2"] }]

/-- On N2, Xn, F1-C and E1, the two ends support mutual authentication by DTLS, by IKEv2 or by both. -/
abbrev interfaceEndsAuthenticateEachOther : Rule (SecurityStep "declares the security that it has for its interfaces") where
  sources := [⟨"33.501", "9.2"⟩, ⟨"33.501", "9.4"⟩, ⟨"33.501", "9.8.2"⟩, ⟨"33.501", "9.8.3"⟩, ⟨"33.501", "9.10"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB", "AMF", "W-AGF", "gNB-CU", "gNB-DU", "gNB-CU-CP", "gNB-CU-UP"]
  applies x := x.inCase interfaceEndsAuthenticateEachOtherCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "supports mutual authentication over N2 by DTLS or IKEv2", done := true }
  broken := { roles := ["NG-RAN"], deed := "supports mutual authentication over N2 by DTLS or IKEv2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interfaceEndsAuthenticateEachOther.watch : Watch interfaceEndsAuthenticateEachOther where read := onOccasion "declares the security that it has for its interfaces" interfaceEndsAuthenticateEachOtherCases

def gatewayMayEndTheTunnelCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is for N2"], deeds := ["uses a SEG to terminate the tunnel"] },
   { who := ["UPF"], so := ["it is for N3"], deeds := ["uses a SEG to terminate the tunnel"] },
   { who := ["W-AGF"], deeds := ["uses a SEG to terminate the tunnel"] },
   { who := ["gNB-CU"], so := ["it is for F1"], deeds := ["uses a SEG to terminate the tunnel"] },
   { who := ["gNB-CU-CP", "gNB-CU-UP"], so := ["it is for E1"], deeds := ["uses a SEG to terminate the tunnel"] },
   { who := ["NF", "UPF", "PCF", "MME"], so := ["it is for another interface of the 5GC, between PLMNs, or based on DIAMETER or GTP"], deeds := ["uses a SEG to terminate the tunnel"] }]

/-- A security gateway may end the tunnel: on the side of the core for N2 and N3, in front of a W-AGF, of the CU for F1, of both parts of the CU for E1, and on the other interfaces of the core. -/
abbrev gatewayMayEndTheTunnel : Rule (SecurityStep "has an IPsec tunnel to end") where
  sources := [⟨"33.501", "9.2"⟩, ⟨"33.501", "9.3"⟩, ⟨"33.501", "9.5"⟩, ⟨"33.501", "9.8.2"⟩, ⟨"33.501", "9.8.3"⟩, ⟨"33.501", "9.9"⟩, ⟨"33.501", "9.10"⟩]
  strength := .may
  actors := ["AMF", "UPF", "W-AGF", "gNB-CU", "gNB-CU-CP", "gNB-CU-UP", "NF", "PCF", "MME"]
  applies x := x.inCase gatewayMayEndTheTunnelCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is for N2", true)], deed := "uses a SEG to terminate the tunnel", done := true }
  broken := { roles := ["AMF"], facts := [("it is for N2", true)], deed := "uses a SEG to terminate the tunnel", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayMayEndTheTunnel.watch : Watch gatewayMayEndTheTunnel where read := onOccasion "has an IPsec tunnel to end" gatewayMayEndTheTunnelCases

def ipsecIsUsedInTheCoreCases : List SecurityCase :=
  [{ who := ["NF", "UPF"], no := ["security is provided by other means"], deeds := ["uses IPsec for the interface"] }]

/-- IPsec is what protects these interfaces, unless security comes by other means, such as a place that is physically safe. -/
abbrev ipsecIsUsedInTheCore : Rule (SecurityStep "protects an interface of the 5GC, or between PLMNs, that is neither service based nor N32") where
  sources := [⟨"33.501", "9.9"⟩]
  strength := .must
  actors := ["NF", "UPF"]
  applies x := x.inCase ipsecIsUsedInTheCoreCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("security is provided by other means", false)], deed := "uses IPsec for the interface", done := true }
  broken := { roles := ["NF"], facts := [("security is provided by other means", false)], deed := "uses IPsec for the interface", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipsecIsUsedInTheCore.watch : Watch ipsecIsUsedInTheCore where read := onOccasion "protects an interface of the 5GC, or between PLMNs, that is neither service based nor N32" ipsecIsUsedInTheCoreCases

/-! ## interfaces based on DIAMETER or GTP (33.501 9.5) -/

def legacyInterfacesSupportNdsCases : List SecurityCase :=
  [{ who := ["NF", "PCF", "MME"], no := ["security is provided by other means"], deeds := ["supports the protection of the interface according to NDS/IP as in 33.210"] }]

/-- Towards what is not 5G, such as IMS over Rx and the MME over N26, protection by NDS/IP is supported, unless security comes by other means. -/
abbrev legacyInterfacesSupportNds : Rule (SecurityStep "has an interface based on DIAMETER or GTP with an entity that is not part of the 5GS") where
  sources := [⟨"33.501", "9.5"⟩]
  strength := .must
  actors := ["NF", "PCF", "MME"]
  applies x := x.inCase legacyInterfacesSupportNdsCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("security is provided by other means", false)], deed := "supports the protection of the interface according to NDS/IP as in 33.210", done := true }
  broken := { roles := ["NF"], facts := [("security is provided by other means", false)], deed := "supports the protection of the interface according to NDS/IP as in 33.210", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def legacyInterfacesSupportNds.watch : Watch legacyInterfacesSupportNds where read := onOccasion "has an interface based on DIAMETER or GTP with an entity that is not part of the 5GS" legacyInterfacesSupportNdsCases

def legacyTlsFollowsTheProfileCases : List SecurityCase :=
  [{ who := ["NF", "PCF", "MME"], so := ["it uses TLS or DTLS"], deeds := ["follows the TLS profile of 6.2 of 33.210", "follows the certificate profile of 6.1.3a of 33.310"] }]

/-- If TLS or DTLS is used there, it follows the profiles of 33.210 and 33.310. -/
abbrev legacyTlsFollowsTheProfile : Rule (SecurityStep "has an interface based on DIAMETER or GTP with an entity that is not part of the 5GS") where
  sources := [⟨"33.501", "9.5"⟩]
  strength := .must
  actors := ["NF", "PCF", "MME"]
  applies x := x.inCase legacyTlsFollowsTheProfileCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("it uses TLS or DTLS", true)], deed := "follows the TLS profile of 6.2 of 33.210", done := true }
  broken := { roles := ["NF"], facts := [("it uses TLS or DTLS", true)], deed := "follows the TLS profile of 6.2 of 33.210", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def legacyTlsFollowsTheProfile.watch : Watch legacyTlsFollowsTheProfile where read := onOccasion "has an interface based on DIAMETER or GTP with an entity that is not part of the 5GS" legacyTlsFollowsTheProfileCases

def oldDiameterSuitesAreGoneCases : List SecurityCase :=
  [{ who := ["NF", "PCF", "MME"], deeds := ["supports the cipher suites of RFC 6733"] }]

/-- The cipher suites that RFC 6733 names for DIAMETER are not supported. -/
abbrev oldDiameterSuitesAreGone : Rule (SecurityStep "has an interface based on DIAMETER or GTP with an entity that is not part of the 5GS") where
  sources := [⟨"33.501", "9.5"⟩]
  strength := .must
  actors := ["NF", "PCF", "MME"]
  applies x := x.inCase oldDiameterSuitesAreGoneCases
  demands x := x.done = false
  respected := { roles := ["NF"], deed := "supports the cipher suites of RFC 6733", done := false }
  broken := { roles := ["NF"], deed := "supports the cipher suites of RFC 6733", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldDiameterSuitesAreGone.watch : Watch oldDiameterSuitesAreGone where read := onOccasion "has an interface based on DIAMETER or GTP with an entity that is not part of the 5GS" oldDiameterSuitesAreGoneCases

end FiveG.Security
