import FiveG.Security.Events

/-! How a primary authentication is framed and started: 33.501 6.0, 6.1.1 and 6.1.2. What each node does from the authentication vector on is in `Authentication.lean`.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## framework of the authentication (33.501 6.0 and 6.1.1) -/

def securityFollowsTheCoreNetworkCases : List SecurityCase :=
  [{ who := ["UE", "ng-eNB"], so := ["the UE selected the EPC"], no := ["the UE selected the 5GC"], deeds := ["uses the security procedures of 33.401"] },
   { who := ["UE", "ng-eNB"], so := ["the UE selected the 5GC"], no := ["the UE selected the EPC"], deeds := ["uses the security procedures of 33.501"] }]

/-- The UE, and the ng-eNB that is connected to both cores, use the security procedures of 33.401 when the UE selected the EPC, and those of 33.501 when it selected the 5GC. -/
abbrev securityFollowsTheCoreNetwork : Rule (SecurityStep "starts security with the core network that the UE selected") where
  sources := [⟨"33.501", "6.0"⟩]
  strength := .must
  actors := ["UE", "ng-eNB"]
  applies x := x.inCase securityFollowsTheCoreNetworkCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the UE selected the EPC", true), ("the UE selected the 5GC", false)], deed := "uses the security procedures of 33.401", done := true }
  broken := { roles := ["UE"], facts := [("the UE selected the EPC", true), ("the UE selected the 5GC", false)], deed := "uses the security procedures of 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityFollowsTheCoreNetwork.watch : Watch securityFollowsTheCoreNetwork where read := onOccasion "starts security with the core network that the UE selected" securityFollowsTheCoreNetworkCases

def securityIsNotOfTheOtherCoreCases : List SecurityCase :=
  [{ who := ["UE", "ng-eNB"], so := ["the UE selected the EPC"], no := ["the UE selected the 5GC"], deeds := ["uses the security procedures of 33.501"] },
   { who := ["UE", "ng-eNB"], so := ["the UE selected the 5GC"], no := ["the UE selected the EPC"], deeds := ["uses the security procedures of 33.401"] }]

/-- Neither uses the procedures of the core network that the UE did not select. -/
abbrev securityIsNotOfTheOtherCore : Rule (SecurityStep "starts security with the core network that the UE selected") where
  sources := [⟨"33.501", "6.0"⟩]
  strength := .must
  actors := ["UE", "ng-eNB"]
  applies x := x.inCase securityIsNotOfTheOtherCoreCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the UE selected the EPC", true), ("the UE selected the 5GC", false)], deed := "uses the security procedures of 33.501", done := false }
  broken := { roles := ["UE"], facts := [("the UE selected the EPC", true), ("the UE selected the 5GC", false)], deed := "uses the security procedures of 33.501", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityIsNotOfTheOtherCore.watch : Watch securityIsNotOfTheOtherCore where read := onOccasion "starts security with the core network that the UE selected" securityIsNotOfTheOtherCoreCases

def bothMethodsAreSupportedCases : List SecurityCase :=
  [{ who := ["UE", "SEAF"], deeds := ["supports EAP-AKA'", "supports 5G AKA"] }]

/-- The UE and the serving network support EAP-AKA' and 5G AKA. -/
abbrev bothMethodsAreSupported : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "6.1.1.1"⟩]
  strength := .must
  actors := ["UE", "SEAF", "AMF"]
  applies x := x.inCase bothMethodsAreSupportedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "supports EAP-AKA'", done := true }
  broken := { roles := ["UE"], deed := "supports EAP-AKA'", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothMethodsAreSupported.watch : Watch bothMethodsAreSupported where read := onOccasion "declares what it supports" bothMethodsAreSupportedCases

def usimIsOnAUiccCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the terminal has a USIM"], deeds := ["has its USIM on a UICC"] },
   { who := ["UE"], so := ["the terminal has 3GPP access capabilities"], deeds := ["has on the UICC the credentials for non-3GPP access"] }]

/-- The USIM is on a UICC. In a terminal that has 3GPP access capabilities, the credentials of EAP-AKA' and 5G AKA for non-3GPP access are on the UICC too. -/
abbrev usimIsOnAUicc : Rule (SecurityStep "is put into service") where
  sources := [⟨"33.501", "6.1.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usimIsOnAUiccCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the terminal has a USIM", true)], deed := "has its USIM on a UICC", done := true }
  broken := { roles := ["UE"], facts := [("the terminal has a USIM", true)], deed := "has its USIM on a UICC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimIsOnAUicc.watch : Watch usimIsOnAUicc where read := onOccasion "is put into service" usimIsOnAUiccCases

def uiccMayBeRemovableCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["has a removable UICC", "has a UICC that cannot be removed"] }]

/-- The UICC may be removable, or not. -/
abbrev uiccMayBeRemovable : Rule (SecurityStep "is put into service") where
  sources := [⟨"33.501", "6.1.1.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase uiccMayBeRemovableCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "has a removable UICC", done := true }
  broken := { roles := ["UE"], deed := "has a removable UICC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uiccMayBeRemovable.watch : Watch uiccMayBeRemovable where read := onOccasion "is put into service" uiccMayBeRemovableCases

def ausfMayStoreKausfCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the policy of the home operator provides for it"], deeds := ["stores KAUSF"] }]

/-- The AUSF may keep KAUSF, safely, until the next authentication, as the policy of the home operator has it. -/
abbrev ausfMayStoreKausf : Rule (SecurityStep "has the KAUSF of a successful authentication") where
  sources := [⟨"33.501", "6.1.1.1"⟩, ⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩, ⟨"33.501", "6.2.2.1"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.inCase ausfMayStoreKausfCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the policy of the home operator provides for it", true)], deed := "stores KAUSF", done := true }
  broken := { roles := ["AUSF"], facts := [("the policy of the home operator provides for it", true)], deed := "stores KAUSF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfMayStoreKausf.watch : Watch ausfMayStoreKausf where read := onOccasion "has the KAUSF of a successful authentication" ausfMayStoreKausfCases

def kausfIsNotStoredAgainstThePolicyCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the policy of the home operator provides for it"], deeds := ["stores KAUSF"] }]

/-- The AUSF keeps no KAUSF when the policy of the home operator does not provide for it. -/
abbrev kausfIsNotStoredAgainstThePolicy : Rule (SecurityStep "has the KAUSF of a successful authentication") where
  sources := [⟨"33.501", "6.1.1.1"⟩, ⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase kausfIsNotStoredAgainstThePolicyCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the policy of the home operator provides for it", false)], deed := "stores KAUSF", done := false }
  broken := { roles := ["AUSF"], facts := [("the policy of the home operator provides for it", false)], deed := "stores KAUSF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kausfIsNotStoredAgainstThePolicy.watch : Watch kausfIsNotStoredAgainstThePolicy where read := onOccasion "has the KAUSF of a successful authentication" kausfIsNotStoredAgainstThePolicyCases

def oneAuthenticationServesSeveralContextsCases : List SecurityCase :=
  [{ who := ["UE", "SEAF"], so := ["a KSEAF is available"], deeds := ["derives the keys from the available KSEAF without a new authentication"] }]

/-- The keys of one more security context can come from the KSEAF that is there, without a new authentication: such as those between the UE and an N3IWF after an authentication over 3GPP access. -/
abbrev oneAuthenticationServesSeveralContexts : Rule (SecurityStep "needs keys for a further security context") where
  sources := [⟨"33.501", "6.1.1.1"⟩]
  strength := .may
  actors := ["UE", "SEAF", "AMF"]
  applies x := x.inCase oneAuthenticationServesSeveralContextsCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("a KSEAF is available", true)], deed := "derives the keys from the available KSEAF without a new authentication", done := true }
  broken := { roles := ["UE"], facts := [("a KSEAF is available", true)], deed := "derives the keys from the available KSEAF without a new authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneAuthenticationServesSeveralContexts.watch : Watch oneAuthenticationServesSeveralContexts where read := onOccasion "needs keys for a further security context" oneAuthenticationServesSeveralContextsCases

def eapRolesAreKeptCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["acts as EAP peer"] },
   { who := ["SEAF"], deeds := ["acts as pass-through authenticator"] },
   { who := ["AUSF"], deeds := ["acts as backend authentication server"] }]

/-- In the EAP framework, the UE is the peer, the SEAF the authenticator that passes the messages through, and the AUSF the authentication server behind it, which ends the method. -/
abbrev eapRolesAreKept : Rule (SecurityStep "takes part in an EAP authentication") where
  sources := [⟨"33.501", "6.1.1.2"⟩]
  strength := .must
  actors := ["UE", "SEAF", "AMF", "AUSF"]
  applies x := x.inCase eapRolesAreKeptCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "acts as EAP peer", done := true }
  broken := { roles := ["UE"], deed := "acts as EAP peer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapRolesAreKept.watch : Watch eapRolesAreKept where read := onOccasion "takes part in an EAP authentication" eapRolesAreKeptCases

def anchorKeyIsBoundToTheServingNetworkCases : List SecurityCase :=
  [{ who := ["ME", "AUSF", "ARPF"], deeds := ["uses the serving network name in the derivation", "makes KSEAF cryptographically separate from KASME"] }]

/-- The serving network name enters the derivations between the long-term key and KSEAF, over 3GPP and over non-3GPP access alike: this binds KSEAF to the serving network, and keeps it apart from a KASME. -/
abbrev anchorKeyIsBoundToTheServingNetwork : Rule (SecurityStep "derives the keys that lead to KSEAF") where
  sources := [⟨"33.501", "6.1.1.3"⟩, ⟨"33.501", "6.1.1.4.1"⟩]
  strength := .must
  actors := ["ME", "UE", "AUSF", "ARPF", "UDM"]
  applies x := x.inCase anchorKeyIsBoundToTheServingNetworkCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "uses the serving network name in the derivation", done := true }
  broken := { roles := ["ME"], deed := "uses the serving network name in the derivation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorKeyIsBoundToTheServingNetwork.watch : Watch anchorKeyIsBoundToTheServingNetwork where read := onOccasion "derives the keys that lead to KSEAF" anchorKeyIsBoundToTheServingNetworkCases

def servingNetworkNameIsBuiltCases : List SecurityCase :=
  [{ who := ["UE", "SEAF"], deeds := ["sets the service code to 5G", "joins the service code and the SN Id, in this order, with a colon"] },
   { who := ["UE"], deeds := ["sets the network identifier to the SN Id of the network that it authenticates to"] },
   { who := ["SEAF"], deeds := ["sets the network identifier to the SN Id of the serving network that the AUSF answers"] }]

/-- The serving network name is the service code "5G", a colon and the identifier of the serving network, in this order. The network is the one that the UE authenticates to; for the SEAF, the one to which the AUSF sends the authentication data. -/
abbrev servingNetworkNameIsBuilt : Rule (SecurityStep "builds the serving network name") where
  sources := [⟨"33.501", "6.1.1.4.1"⟩, ⟨"33.501", "6.1.1.4.2"⟩, ⟨"33.501", "6.1.1.4.3"⟩]
  strength := .must
  actors := ["UE", "SEAF", "AMF"]
  applies x := x.inCase servingNetworkNameIsBuiltCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sets the service code to 5G", done := true }
  broken := { roles := ["UE"], deed := "sets the service code to 5G", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingNetworkNameIsBuilt.watch : Watch servingNetworkNameIsBuilt where read := onOccasion "builds the serving network name" servingNetworkNameIsBuiltCases

def snIdHasItsFormatCases : List SecurityCase :=
  [{ who := ["UE", "SEAF"], no := ["the serving network is a standalone non-public network"], deeds := ["writes the SN Id as the SNN-network-identifier of 24.501"] }]

/-- Except in a standalone non-public network, the identifier of the serving network is the SNN-network-identifier of 24.501. -/
abbrev snIdHasItsFormat : Rule (SecurityStep "builds the serving network name") where
  sources := [⟨"33.501", "6.1.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SEAF", "AMF"]
  applies x := x.inCase snIdHasItsFormatCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the serving network is a standalone non-public network", false)], deed := "writes the SN Id as the SNN-network-identifier of 24.501", done := true }
  broken := { roles := ["UE"], facts := [("the serving network is a standalone non-public network", false)], deed := "writes the SN Id as the SNN-network-identifier of 24.501", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snIdHasItsFormat.watch : Watch snIdHasItsFormat where read := onOccasion "builds the serving network name" snIdHasItsFormatCases

/-! ## start of the authentication (33.501 6.1.2) -/

def seafMayStartAuthenticationCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["starts an authentication of the UE"] }]

/-- The SEAF may authenticate the UE during any procedure that sets up a signalling connection with it, as its policy says. -/
abbrev seafMayStartAuthentication : Rule (SecurityStep "has a procedure that establishes a signalling connection with a UE") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .may
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafMayStartAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "starts an authentication of the UE", done := true }
  broken := { roles := ["SEAF"], deed := "starts an authentication of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafMayStartAuthentication.watch : Watch seafMayStartAuthentication where read := onOccasion "has a procedure that establishes a signalling connection with a UE" seafMayStartAuthenticationCases

def ueRegistersWithoutItsSupiCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the registration is for emergency services"], deeds := ["identifies itself with its SUCI or its 5G-GUTI"] }]

/-- In a REGISTRATION REQUEST, the UE names itself with its SUCI or its 5G-GUTI. An emergency registration is apart: 10.2.2 lets a UE that has nothing else give its PEI. -/
abbrev ueRegistersWithoutItsSupi : Rule (SecurityStep "registers") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueRegistersWithoutItsSupiCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the registration is for emergency services", false)], deed := "identifies itself with its SUCI or its 5G-GUTI", done := true }
  broken := { roles := ["UE"], facts := [("the registration is for emergency services", false)], deed := "identifies itself with its SUCI or its 5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRegistersWithoutItsSupi.watch : Watch ueRegistersWithoutItsSupi where read := onOccasion "registers" ueRegistersWithoutItsSupiCases

def seafCallsTheAusfCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["sends the AUSF an authentication request", "gives the serving network name"] }]

/-- To authenticate a UE, the SEAF sends the AUSF a Nausf_UEAuthentication_Authenticate Request, with the serving network name. -/
abbrev seafCallsTheAusf : Rule (SecurityStep "wishes to authenticate a UE") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafCallsTheAusfCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "sends the AUSF an authentication request", done := true }
  broken := { roles := ["SEAF"], deed := "sends the AUSF an authentication request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafCallsTheAusf.watch : Watch seafCallsTheAusf where read := onOccasion "wishes to authenticate a UE" seafCallsTheAusfCases

def seafGivesTheRightIdentityCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["it has a valid 5G-GUTI and re-authenticates the UE"], deeds := ["gives the SUPI"] },
   { who := ["SEAF"], no := ["it has a valid 5G-GUTI and re-authenticates the UE"], deeds := ["gives the SUCI"] }]

/-- The request holds the SUPI when the SEAF re-authenticates a UE whose 5G-GUTI is valid, the SUCI otherwise. -/
abbrev seafGivesTheRightIdentity : Rule (SecurityStep "wishes to authenticate a UE") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafGivesTheRightIdentityCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("it has a valid 5G-GUTI and re-authenticates the UE", true)], deed := "gives the SUPI", done := true }
  broken := { roles := ["SEAF"], facts := [("it has a valid 5G-GUTI and re-authenticates the UE", true)], deed := "gives the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafGivesTheRightIdentity.watch : Watch seafGivesTheRightIdentity where read := onOccasion "wishes to authenticate a UE" seafGivesTheRightIdentityCases

def seafGivesOneIdentityCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["it has a valid 5G-GUTI and re-authenticates the UE"], deeds := ["gives the SUCI"] },
   { who := ["SEAF"], no := ["it has a valid 5G-GUTI and re-authenticates the UE"], deeds := ["gives the SUPI"] }]

/-- The request holds one or the other: no SUCI when the SUPI is due, and no SUPI in the other cases. -/
abbrev seafGivesOneIdentity : Rule (SecurityStep "wishes to authenticate a UE") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafGivesOneIdentityCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("it has a valid 5G-GUTI and re-authenticates the UE", true)], deed := "gives the SUCI", done := false }
  broken := { roles := ["SEAF"], facts := [("it has a valid 5G-GUTI and re-authenticates the UE", true)], deed := "gives the SUCI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafGivesOneIdentity.watch : Watch seafGivesOneIdentity where read := onOccasion "wishes to authenticate a UE" seafGivesOneIdentityCases

def seafMayTellDisasterRoamingCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["the UE uses the Disaster Roaming service"], deeds := ["gives the Disaster Roaming service indication"] }]

/-- The request may say that the UE asks for the Disaster Roaming service. -/
abbrev seafMayTellDisasterRoaming : Rule (SecurityStep "wishes to authenticate a UE") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .may
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafMayTellDisasterRoamingCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("the UE uses the Disaster Roaming service", true)], deed := "gives the Disaster Roaming service indication", done := true }
  broken := { roles := ["SEAF"], facts := [("the UE uses the Disaster Roaming service", true)], deed := "gives the Disaster Roaming service indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafMayTellDisasterRoaming.watch : Watch seafMayTellDisasterRoaming where read := onOccasion "wishes to authenticate a UE" seafMayTellDisasterRoamingCases

def seafTellsNoOtherDisasterRoamingCases : List SecurityCase :=
  [{ who := ["SEAF"], no := ["the UE uses the Disaster Roaming service"], deeds := ["gives the Disaster Roaming service indication"] }]

/-- The request does not say Disaster Roaming for a UE that does not use this service. -/
abbrev seafTellsNoOtherDisasterRoaming : Rule (SecurityStep "wishes to authenticate a UE") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafTellsNoOtherDisasterRoamingCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("the UE uses the Disaster Roaming service", false)], deed := "gives the Disaster Roaming service indication", done := false }
  broken := { roles := ["SEAF"], facts := [("the UE uses the Disaster Roaming service", false)], deed := "gives the Disaster Roaming service indication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafTellsNoOtherDisasterRoaming.watch : Watch seafTellsNoOtherDisasterRoaming where read := onOccasion "wishes to authenticate a UE" seafTellsNoOtherDisasterRoamingCases

def ausfChecksTheServingNetworkCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the request has the 3gpp-Sbi-Originating-Network-Id header"], deeds := ["checks that the network of the header is entitled to the serving network name"] }]

/-- The AUSF checks that the SEAF, in the network that the 3gpp-Sbi-Originating-Network-Id header names, is entitled to the serving network name that it gives. -/
abbrev ausfChecksTheServingNetwork : Rule (SecurityStep "receives an authentication request from a SEAF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfChecksTheServingNetworkCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the request has the 3gpp-Sbi-Originating-Network-Id header", true)], deed := "checks that the network of the header is entitled to the serving network name", done := true }
  broken := { roles := ["AUSF"], facts := [("the request has the 3gpp-Sbi-Originating-Network-Id header", true)], deed := "checks that the network of the header is entitled to the serving network name", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfChecksTheServingNetwork.watch : Watch ausfChecksTheServingNetwork where read := onOccasion "receives an authentication request from a SEAF" ausfChecksTheServingNetworkCases

def ausfMayRelyOnTheNameCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the request has the 3gpp-Sbi-Originating-Network-Id header"], deeds := ["authorises the serving network by the serving network name alone"] }]

/-- Without this header, the AUSF may authorise the serving network by the name that the request gives. -/
abbrev ausfMayRelyOnTheName : Rule (SecurityStep "receives an authentication request from a SEAF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.inCase ausfMayRelyOnTheNameCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the request has the 3gpp-Sbi-Originating-Network-Id header", false)], deed := "authorises the serving network by the serving network name alone", done := true }
  broken := { roles := ["AUSF"], facts := [("the request has the 3gpp-Sbi-Originating-Network-Id header", false)], deed := "authorises the serving network by the serving network name alone", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfMayRelyOnTheName.watch : Watch ausfMayRelyOnTheName where read := onOccasion "receives an authentication request from a SEAF" ausfMayRelyOnTheNameCases

def ausfDoesNotRelyOnTheNameAloneCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the request has the 3gpp-Sbi-Originating-Network-Id header"], deeds := ["authorises the serving network by the serving network name alone"] }]

/-- With the header, the name alone is not enough. -/
abbrev ausfDoesNotRelyOnTheNameAlone : Rule (SecurityStep "receives an authentication request from a SEAF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfDoesNotRelyOnTheNameAloneCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the request has the 3gpp-Sbi-Originating-Network-Id header", true)], deed := "authorises the serving network by the serving network name alone", done := false }
  broken := { roles := ["AUSF"], facts := [("the request has the 3gpp-Sbi-Originating-Network-Id header", true)], deed := "authorises the serving network by the serving network name alone", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfDoesNotRelyOnTheNameAlone.watch : Watch ausfDoesNotRelyOnTheNameAlone where read := onOccasion "receives an authentication request from a SEAF" ausfDoesNotRelyOnTheNameAloneCases

def ausfStoresTheNameCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["stores the serving network name temporarily"] }]

/-- The AUSF keeps the serving network name for a time. -/
abbrev ausfStoresTheName : Rule (SecurityStep "receives an authentication request from a SEAF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfStoresTheNameCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "stores the serving network name temporarily", done := true }
  broken := { roles := ["AUSF"], deed := "stores the serving network name temporarily", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfStoresTheName.watch : Watch ausfStoresTheName where read := onOccasion "receives an authentication request from a SEAF" ausfStoresTheNameCases

def unentitledNetworkIsToldCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the serving network is entitled to the serving network name"], deeds := ["answers that the serving network is not authorised"] }]

/-- A serving network that is not entitled to the name gets the answer that it is not authorised. -/
abbrev unentitledNetworkIsTold : Rule (SecurityStep "receives an authentication request from a SEAF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase unentitledNetworkIsToldCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the serving network is entitled to the serving network name", false)], deed := "answers that the serving network is not authorised", done := true }
  broken := { roles := ["AUSF"], facts := [("the serving network is entitled to the serving network name", false)], deed := "answers that the serving network is not authorised", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unentitledNetworkIsTold.watch : Watch unentitledNetworkIsTold where read := onOccasion "receives an authentication request from a SEAF" unentitledNetworkIsToldCases

def entitledNetworkIsNotRefusedCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the serving network is entitled to the serving network name"], deeds := ["answers that the serving network is not authorised"] }]

/-- A serving network that is entitled to the name does not get this answer. -/
abbrev entitledNetworkIsNotRefused : Rule (SecurityStep "receives an authentication request from a SEAF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase entitledNetworkIsNotRefusedCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the serving network is entitled to the serving network name", true)], deed := "answers that the serving network is not authorised", done := false }
  broken := { roles := ["AUSF"], facts := [("the serving network is entitled to the serving network name", true)], deed := "answers that the serving network is not authorised", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entitledNetworkIsNotRefused.watch : Watch entitledNetworkIsNotRefused where read := onOccasion "receives an authentication request from a SEAF" entitledNetworkIsNotRefusedCases

def ausfChecksDisasterRoamingCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the request is for Disaster Roaming"], deeds := ["checks its local configuration for Disaster Roaming"] },
   { who := ["AUSF"], so := ["the request is for Disaster Roaming", "its local configuration allows the Disaster Roaming", "the serving network is entitled to the serving network name"], deeds := ["asks the UDM for authentication data"] }]

/-- For Disaster Roaming, the AUSF looks at its local configuration, and asks the UDM for authentication data if this allows it. -/
abbrev ausfChecksDisasterRoaming : Rule (SecurityStep "receives an authentication request from a SEAF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfChecksDisasterRoamingCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the request is for Disaster Roaming", true)], deed := "checks its local configuration for Disaster Roaming", done := true }
  broken := { roles := ["AUSF"], facts := [("the request is for Disaster Roaming", true)], deed := "checks its local configuration for Disaster Roaming", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfChecksDisasterRoaming.watch : Watch ausfChecksDisasterRoaming where read := onOccasion "receives an authentication request from a SEAF" ausfChecksDisasterRoamingCases

def ausfStopsForbiddenDisasterRoamingCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the request is for Disaster Roaming"], no := ["its local configuration allows the Disaster Roaming"], deeds := ["asks the UDM for authentication data"] }]

/-- When the configuration does not allow the Disaster Roaming, the AUSF does not ask the UDM. -/
abbrev ausfStopsForbiddenDisasterRoaming : Rule (SecurityStep "receives an authentication request from a SEAF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfStopsForbiddenDisasterRoamingCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the request is for Disaster Roaming", true), ("its local configuration allows the Disaster Roaming", false)], deed := "asks the UDM for authentication data", done := false }
  broken := { roles := ["AUSF"], facts := [("the request is for Disaster Roaming", true), ("its local configuration allows the Disaster Roaming", false)], deed := "asks the UDM for authentication data", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfStopsForbiddenDisasterRoaming.watch : Watch ausfStopsForbiddenDisasterRoaming where read := onOccasion "receives an authentication request from a SEAF" ausfStopsForbiddenDisasterRoamingCases

def ausfAsksTheUdmCompletelyCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["gives the SUCI or the SUPI", "gives the serving network name"] },
   { who := ["AUSF"], so := ["the SEAF gave the Disaster Roaming service indication"], deeds := ["gives the Disaster Roaming service indication"] }]

/-- The request to the UDM holds the SUCI or the SUPI and the serving network name, and the Disaster Roaming indication if the SEAF gave it. -/
abbrev ausfAsksTheUdmCompletely : Rule (SecurityStep "asks the UDM for authentication data") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfAsksTheUdmCompletelyCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "gives the SUCI or the SUPI", done := true }
  broken := { roles := ["AUSF"], deed := "gives the SUCI or the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfAsksTheUdmCompletely.watch : Watch ausfAsksTheUdmCompletely where read := onOccasion "asks the UDM for authentication data" ausfAsksTheUdmCompletelyCases

def ausfAddsNoDisasterRoamingCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the SEAF gave the Disaster Roaming service indication"], deeds := ["gives the Disaster Roaming service indication"] }]

/-- The AUSF does not say Disaster Roaming when the SEAF did not. -/
abbrev ausfAddsNoDisasterRoaming : Rule (SecurityStep "asks the UDM for authentication data") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfAddsNoDisasterRoamingCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the SEAF gave the Disaster Roaming service indication", false)], deed := "gives the Disaster Roaming service indication", done := false }
  broken := { roles := ["AUSF"], facts := [("the SEAF gave the Disaster Roaming service indication", false)], deed := "gives the Disaster Roaming service indication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfAddsNoDisasterRoaming.watch : Watch ausfAddsNoDisasterRoaming where read := onOccasion "asks the UDM for authentication data" ausfAddsNoDisasterRoamingCases

def udmFindsTheSupiCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the request has a SUCI"], deeds := ["invokes the SIDF"] },
   { who := ["SIDF"], so := ["the request has a SUCI"], deeds := ["de-conceals the SUCI before the request is processed"] }]

/-- When the request names the UE by its SUCI, the UDM calls the SIDF, which finds the SUPI before the UDM goes on. -/
abbrev udmFindsTheSupi : Rule (SecurityStep "is asked for authentication data by the AUSF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["UDM", "SIDF"]
  applies x := x.inCase udmFindsTheSupiCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the request has a SUCI", true)], deed := "invokes the SIDF", done := true }
  broken := { roles := ["UDM"], facts := [("the request has a SUCI", true)], deed := "invokes the SIDF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmFindsTheSupi.watch : Watch udmFindsTheSupi where read := onOccasion "is asked for authentication data by the AUSF" udmFindsTheSupiCases

def udmChoosesTheMethodCases : List SecurityCase :=
  [{ who := ["UDM", "ARPF"], no := ["the request is for Disaster Roaming"], deeds := ["chooses the authentication method from the SUPI"] },
   { who := ["UDM", "ARPF"], so := ["the request is for Disaster Roaming", "its local configuration allows the Disaster Roaming"], deeds := ["chooses the authentication method from the SUPI"] }]

/-- The UDM/ARPF chooses the authentication method from the SUPI. -/
abbrev udmChoosesTheMethod : Rule (SecurityStep "is asked for authentication data by the AUSF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["UDM", "ARPF"]
  applies x := x.inCase udmChoosesTheMethodCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the request is for Disaster Roaming", false)], deed := "chooses the authentication method from the SUPI", done := true }
  broken := { roles := ["UDM"], facts := [("the request is for Disaster Roaming", false)], deed := "chooses the authentication method from the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmChoosesTheMethod.watch : Watch udmChoosesTheMethod where read := onOccasion "is asked for authentication data by the AUSF" udmChoosesTheMethodCases

def udmChecksDisasterRoamingCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the request is for Disaster Roaming"], deeds := ["checks its local configuration for Disaster Roaming"] },
   { who := ["UDM"], so := ["the request is for Disaster Roaming", "its local configuration allows the Disaster Roaming"], deeds := ["proceeds with the chosen authentication method"] }]

/-- For Disaster Roaming, the UDM looks at its local configuration, and goes on with the method that it chose if this allows it. -/
abbrev udmChecksDisasterRoaming : Rule (SecurityStep "is asked for authentication data by the AUSF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmChecksDisasterRoamingCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the request is for Disaster Roaming", true)], deed := "checks its local configuration for Disaster Roaming", done := true }
  broken := { roles := ["UDM"], facts := [("the request is for Disaster Roaming", true)], deed := "checks its local configuration for Disaster Roaming", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmChecksDisasterRoaming.watch : Watch udmChecksDisasterRoaming where read := onOccasion "is asked for authentication data by the AUSF" udmChecksDisasterRoamingCases

def udmStopsForbiddenDisasterRoamingCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the request is for Disaster Roaming"], no := ["its local configuration allows the Disaster Roaming"], deeds := ["proceeds with the chosen authentication method"] }]

/-- When the configuration does not allow the Disaster Roaming, the UDM does not go on. -/
abbrev udmStopsForbiddenDisasterRoaming : Rule (SecurityStep "is asked for authentication data by the AUSF") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmStopsForbiddenDisasterRoamingCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the request is for Disaster Roaming", true), ("its local configuration allows the Disaster Roaming", false)], deed := "proceeds with the chosen authentication method", done := false }
  broken := { roles := ["UDM"], facts := [("the request is for Disaster Roaming", true), ("its local configuration allows the Disaster Roaming", false)], deed := "proceeds with the chosen authentication method", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmStopsForbiddenDisasterRoaming.watch : Watch udmStopsForbiddenDisasterRoaming where read := onOccasion "is asked for authentication data by the AUSF" udmStopsForbiddenDisasterRoamingCases

end FiveG.Security
