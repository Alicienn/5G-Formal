import FiveG.Security.Events

/-! What 33.501 asks of the UE for the subscriber (5.2.4, 5.2.5, 5.10, 5.12), and of the gNB and the ng-eNB (5.3, 5.4).
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## the credentials and the privacy of the subscriber in the UE (33.501 5.2.4, 5.2.5, 5.12) -/

def credentialsAreInTamperResistantHardwareCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["protects the integrity of the credentials in tamper-resistant hardware", "keeps the long-term keys secret in tamper-resistant hardware"] }]

/-- A component that resists tampering, inside the UE, protects the integrity of the subscription credentials and the secrecy of their long-term keys. -/
abbrev credentialsAreInTamperResistantHardware : Rule (SecurityStep "holds subscription credentials") where
  sources := [⟨"33.501", "5.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase credentialsAreInTamperResistantHardwareCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "protects the integrity of the credentials in tamper-resistant hardware", done := true }
  broken := { roles := ["UE"], deed := "protects the integrity of the credentials in tamper-resistant hardware", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def credentialsAreInTamperResistantHardware.watch : Watch credentialsAreInTamperResistantHardware where read := onOccasion "holds subscription credentials" credentialsAreInTamperResistantHardwareCases

def longTermKeyIsNeverClearOutsideCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["has a long-term key in the clear outside the tamper-resistant hardware"] }]

/-- No long-term key can be read outside this component. -/
abbrev longTermKeyIsNeverClearOutside : Rule (SecurityStep "holds subscription credentials") where
  sources := [⟨"33.501", "5.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase longTermKeyIsNeverClearOutsideCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "has a long-term key in the clear outside the tamper-resistant hardware", done := false }
  broken := { roles := ["UE"], deed := "has a long-term key in the clear outside the tamper-resistant hardware", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longTermKeyIsNeverClearOutside.watch : Watch longTermKeyIsNeverClearOutside where read := onOccasion "holds subscription credentials" longTermKeyIsNeverClearOutsideCases

def authenticationRunsInTamperResistantHardwareCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["runs it within the tamper-resistant hardware"] }]

/-- The algorithms of authentication that use the credentials always run within this component. -/
abbrev authenticationRunsInTamperResistantHardware : Rule (SecurityStep "runs an authentication algorithm on the subscription credentials") where
  sources := [⟨"33.501", "5.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase authenticationRunsInTamperResistantHardwareCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "runs it within the tamper-resistant hardware", done := true }
  broken := { roles := ["UE"], deed := "runs it within the tamper-resistant hardware", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationRunsInTamperResistantHardware.watch : Watch authenticationRunsInTamperResistantHardware where read := onOccasion "runs an authentication algorithm on the subscription credentials" authenticationRunsInTamperResistantHardwareCases

def uePrivacyIsSupportedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["supports the 5G-GUTI"] },
   { who := ["ME"], deeds := ["supports the null-scheme"] }]

/-- The UE supports the 5G-GUTI, and its ME the null-scheme. -/
abbrev uePrivacyIsSupported : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase uePrivacyIsSupportedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "supports the 5G-GUTI", done := true }
  broken := { roles := ["UE"], deed := "supports the 5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uePrivacyIsSupported.watch : Watch uePrivacyIsSupported where read := onOccasion "declares what it supports" uePrivacyIsSupportedCases

def supiIsNotSentInClearCases : List SecurityCase :=
  [{ who := ["UE", "AMF", "NG-RAN"], no := ["the call is an emergency call without authentication"], deeds := ["gives the SUPI in the clear beyond its routing information"] }]

/-- The SUPI should not go over NG-RAN in the clear, its routing information (such as MCC and MNC) excepted. -/
abbrev supiIsNotSentInClear : Rule (SecurityStep "sends an identity of the subscriber over NG-RAN") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .should
  actors := ["UE", "AMF", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase supiIsNotSentInClearCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the call is an emergency call without authentication", false)], deed := "gives the SUPI in the clear beyond its routing information", done := false }
  broken := { roles := ["UE"], facts := [("the call is an emergency call without authentication", false)], deed := "gives the SUPI in the clear beyond its routing information", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiIsNotSentInClear.watch : Watch supiIsNotSentInClear where read := onOccasion "sends an identity of the subscriber over NG-RAN" supiIsNotSentInClearCases

def supiMayBeClearInEmergencyCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the call is an emergency call without authentication"], deeds := ["gives the SUPI in the clear beyond its routing information"] }]

/-- An emergency call without authentication does not have to hide the SUPI. -/
abbrev supiMayBeClearInEmergency : Rule (SecurityStep "sends an identity of the subscriber over NG-RAN") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase supiMayBeClearInEmergencyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the call is an emergency call without authentication", true)], deed := "gives the SUPI in the clear beyond its routing information", done := true }
  broken := { roles := ["UE"], facts := [("the call is an emergency call without authentication", true)], deed := "gives the SUPI in the clear beyond its routing information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiMayBeClearInEmergency.watch : Watch supiMayBeClearInEmergency where read := onOccasion "sends an identity of the subscriber over NG-RAN" supiMayBeClearInEmergencyCases

def privacyDataIsInTheUsimCases : List SecurityCase :=
  [{ who := ["USIM"], so := ["the home network provisioned its public key"], deeds := ["stores the Home Network Public Key"] },
   { who := ["USIM"], so := ["the home network provisioned the identifier of its public key"], deeds := ["stores the Home Network Public Key Identifier"] },
   { who := ["USIM"], so := ["the home network provisioned a protection scheme"], deeds := ["stores the protection scheme identifier"] },
   { who := ["USIM"], so := ["the home network told who calculates the SUCI"], deeds := ["stores the SUCI calculation indication"] },
   { who := ["USIM"], so := ["the home network provisioned a Routing Indicator"], deeds := ["stores the Routing Indicator"] }]

/-- The USIM is where these are stored: the public key of the home network, its identifier, the identifier of the protection scheme, the indication of who calculates the SUCI, and the Routing Indicator. The home network may have left one out, as the text itself supposes for the key and for the Routing Indicator. -/
abbrev privacyDataIsInTheUsim : Rule (SecurityStep "holds the data that conceals the SUPI") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase privacyDataIsInTheUsimCases
  demands x := x.done = true
  respected := { roles := ["USIM"], facts := [("the home network provisioned its public key", true)], deed := "stores the Home Network Public Key", done := true }
  broken := { roles := ["USIM"], facts := [("the home network provisioned its public key", true)], deed := "stores the Home Network Public Key", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def privacyDataIsInTheUsim.watch : Watch privacyDataIsInTheUsim where read := onOccasion "holds the data that conceals the SUPI" privacyDataIsInTheUsimCases

def sucierIsTheOneIndicatedCases : List SecurityCase :=
  [{ who := ["USIM"], so := ["the USIM indicates that the USIM calculates the SUCI"], deeds := ["calculates the SUCI in the USIM"] },
   { who := ["ME"], no := ["the USIM indicates that the USIM calculates the SUCI"], deeds := ["calculates the SUCI in the ME"] }]

/-- The USIM says whether it calculates the SUCI itself; otherwise the ME does. -/
abbrev sucierIsTheOneIndicated : Rule (SecurityStep "needs a SUCI") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .must
  actors := ["USIM", "ME", "UE"]
  applies x := x.inCase sucierIsTheOneIndicatedCases
  demands x := x.done = true
  respected := { roles := ["USIM"], facts := [("the USIM indicates that the USIM calculates the SUCI", true)], deed := "calculates the SUCI in the USIM", done := true }
  broken := { roles := ["USIM"], facts := [("the USIM indicates that the USIM calculates the SUCI", true)], deed := "calculates the SUCI in the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sucierIsTheOneIndicated.watch : Watch sucierIsTheOneIndicated where read := onOccasion "needs a SUCI" sucierIsTheOneIndicatedCases

def sucierIsNoOtherCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM indicates that the USIM calculates the SUCI"], deeds := ["calculates the SUCI in the ME"] },
   { who := ["USIM"], no := ["the USIM indicates that the USIM calculates the SUCI"], deeds := ["calculates the SUCI in the USIM"] }]

/-- The one that the indication does not designate does not calculate the SUCI. -/
abbrev sucierIsNoOther : Rule (SecurityStep "needs a SUCI") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .must
  actors := ["ME", "UE", "USIM"]
  applies x := x.inCase sucierIsNoOtherCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("the USIM indicates that the USIM calculates the SUCI", true)], deed := "calculates the SUCI in the ME", done := false }
  broken := { roles := ["ME"], facts := [("the USIM indicates that the USIM calculates the SUCI", true)], deed := "calculates the SUCI in the ME", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sucierIsNoOther.watch : Watch sucierIsNoOther where read := onOccasion "needs a SUCI" sucierIsNoOtherCases

def nullSchemeWithoutKeyCases : List SecurityCase :=
  [{ who := ["ME"], no := ["the home network provisioned its public key"], deeds := ["uses the null-scheme"] }]

/-- When the home network put no public key in the USIM, the ME uses the null-scheme. -/
abbrev nullSchemeWithoutKey : Rule (SecurityStep "calculates a SUCI") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase nullSchemeWithoutKeyCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the home network provisioned its public key", false)], deed := "uses the null-scheme", done := true }
  broken := { roles := ["ME"], facts := [("the home network provisioned its public key", false)], deed := "uses the null-scheme", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullSchemeWithoutKey.watch : Watch nullSchemeWithoutKey where read := onOccasion "calculates a SUCI" nullSchemeWithoutKeyCases

def routingIndicatorDefaultCases : List SecurityCase :=
  [{ who := ["ME"], no := ["the USIM holds a Routing Indicator"], deeds := ["uses the default Routing Indicator of 23.003"] }]

/-- When the USIM holds no Routing Indicator, the ME sets it to the default value of 23.003. -/
abbrev routingIndicatorDefault : Rule (SecurityStep "calculates a SUCI") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase routingIndicatorDefaultCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the USIM holds a Routing Indicator", false)], deed := "uses the default Routing Indicator of 23.003", done := true }
  broken := { roles := ["ME"], facts := [("the USIM holds a Routing Indicator", false)], deed := "uses the default Routing Indicator of 23.003", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingIndicatorDefault.watch : Watch routingIndicatorDefault where read := onOccasion "calculates a SUCI" routingIndicatorDefaultCases

def routingIndicatorNoDefaultCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM holds a Routing Indicator"], deeds := ["uses the default Routing Indicator of 23.003"] }]

/-- The default value is for the lack of a Routing Indicator: the ME does not use it in place of the one that the USIM holds. -/
abbrev routingIndicatorNoDefault : Rule (SecurityStep "calculates a SUCI") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase routingIndicatorNoDefaultCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("the USIM holds a Routing Indicator", true)], deed := "uses the default Routing Indicator of 23.003", done := false }
  broken := { roles := ["ME"], facts := [("the USIM holds a Routing Indicator", true)], deed := "uses the default Routing Indicator of 23.003", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingIndicatorNoDefault.watch : Watch routingIndicatorNoDefault where read := onOccasion "calculates a SUCI" routingIndicatorNoDefaultCases

def privacyIsControlledByTheHomeNetworkCases : List SecurityCase :=
  [{ who := ["USIM", "ME"], no := ["the home network operator asks for it"], deeds := ["changes the privacy data of the USIM", "turns the privacy of the subscriber on or off"] }]

/-- The home network operator alone controls the privacy data in the USIM (its public key with the identifier, the scheme, the Routing Indicator, the indication of who calculates the SUCI) and whether the privacy of the subscriber is on. -/
abbrev privacyIsControlledByTheHomeNetwork : Rule (SecurityStep "is asked to change the privacy of the subscriber") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .must
  actors := ["USIM", "ME", "UE"]
  applies x := x.inCase privacyIsControlledByTheHomeNetworkCases
  demands x := x.done = false
  respected := { roles := ["USIM"], facts := [("the home network operator asks for it", false)], deed := "changes the privacy data of the USIM", done := false }
  broken := { roles := ["USIM"], facts := [("the home network operator asks for it", false)], deed := "changes the privacy data of the USIM", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def privacyIsControlledByTheHomeNetwork.watch : Watch privacyIsControlledByTheHomeNetwork where read := onOccasion "is asked to change the privacy of the subscriber" privacyIsControlledByTheHomeNetworkCases

def peiWaitsForNasSecurityCases : List SecurityCase :=
  [{ who := ["UE"], no := ["NAS security is established", "it is an emergency registration in which no NAS security can be established"], deeds := ["sends the PEI in NAS"] }]

/-- The UE sends its PEI in NAS once a NAS security context is established, not before; an emergency registration in which none can be established is apart. -/
abbrev peiWaitsForNasSecurity : Rule (SecurityStep "may have to tell its PEI") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase peiWaitsForNasSecurityCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("NAS security is established", false), ("it is an emergency registration in which no NAS security can be established", false)], deed := "sends the PEI in NAS", done := false }
  broken := { roles := ["UE"], facts := [("NAS security is established", false), ("it is an emergency registration in which no NAS security can be established", false)], deed := "sends the PEI in NAS", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiWaitsForNasSecurity.watch : Watch peiWaitsForNasSecurity where read := onOccasion "may have to tell its PEI" peiWaitsForNasSecurityCases

def peiInEmergencyCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is an emergency registration in which no NAS security can be established"], no := ["NAS security is established"], deeds := ["sends the PEI in NAS"] }]

/-- In an emergency registration in which no NAS security context can be established, the UE may send its PEI all the same. -/
abbrev peiInEmergency : Rule (SecurityStep "may have to tell its PEI") where
  sources := [⟨"33.501", "5.2.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase peiInEmergencyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is an emergency registration in which no NAS security can be established", true), ("NAS security is established", false)], deed := "sends the PEI in NAS", done := true }
  broken := { roles := ["UE"], facts := [("it is an emergency registration in which no NAS security can be established", true), ("NAS security is established", false)], deed := "sends the PEI in NAS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiInEmergency.watch : Watch peiInEmergency where read := onOccasion "may have to tell its PEI" peiInEmergencyCases

def residentialGatewayHasAUiccCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["has a UICC", "has its subscription credentials in the UICC"] }]

/-- A 5G-RG has a UICC, and its subscription credentials are in it. -/
abbrev residentialGatewayHasAUicc : Rule (SecurityStep "is put into service") where
  sources := [⟨"33.501", "5.12"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase residentialGatewayHasAUiccCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "has a UICC", done := true }
  broken := { roles := ["5G-RG"], deed := "has a UICC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def residentialGatewayHasAUicc.watch : Watch residentialGatewayHasAUicc where read := onOccasion "is put into service" residentialGatewayHasAUiccCases

def residentialGatewayStoresTheKeyCases : List SecurityCase :=
  [{ who := ["5G-RG"], so := ["the home network provisioned its public key"], deeds := ["stores the Home Network Public Key in the UICC"] }]

/-- A 5G-RG stores the public key of the home network, which conceals the SUPI, in the UICC, if the operator of this network provisioned one. -/
abbrev residentialGatewayStoresTheKey : Rule (SecurityStep "holds the data that conceals the SUPI") where
  sources := [⟨"33.501", "5.12"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase residentialGatewayStoresTheKeyCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], facts := [("the home network provisioned its public key", true)], deed := "stores the Home Network Public Key in the UICC", done := true }
  broken := { roles := ["5G-RG"], facts := [("the home network provisioned its public key", true)], deed := "stores the Home Network Public Key in the UICC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def residentialGatewayStoresTheKey.watch : Watch residentialGatewayStoresTheKey where read := onOccasion "holds the data that conceals the SUPI" residentialGatewayStoresTheKeyCases

def residentialGatewayIsAUeCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["supports the security requirements and features of a UE"] }]

/-- A 5G-RG supports all that clause 5.2 asks of a UE. In this vocabulary it holds the role of a UE too, so that each rule on the UE judges it. -/
abbrev residentialGatewayIsAUe : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.12"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase residentialGatewayIsAUeCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "supports the security requirements and features of a UE", done := true }
  broken := { roles := ["5G-RG"], deed := "supports the security requirements and features of a UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def residentialGatewayIsAUe.watch : Watch residentialGatewayIsAUe where read := onOccasion "declares what it supports" residentialGatewayIsAUeCases

def securityIsVisibleCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["tells the applications the AS confidentiality, its algorithm and its bearers", "tells the applications the AS integrity, its algorithm and its bearers", "tells the applications the NAS confidentiality and its algorithm", "tells the applications the NAS integrity and its algorithm", "tells the security of each PDU session apart"] }]

/-- The UE tells its applications, for each PDU session apart, what protects them: for the AS, whether there is ciphering and integrity, with which algorithm and on which bearers; for NAS, whether there is ciphering and integrity, and with which algorithm. -/
abbrev securityIsVisible : Rule (SecurityStep "has security running for a PDU session") where
  sources := [⟨"33.501", "5.10.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase securityIsVisibleCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "tells the applications the AS confidentiality, its algorithm and its bearers", done := true }
  broken := { roles := ["UE"], deed := "tells the applications the AS confidentiality, its algorithm and its bearers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityIsVisible.watch : Watch securityIsVisible where read := onOccasion "has security running for a PDU session" securityIsVisibleCases

def servingNetworkIsVisibleCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["makes the identifier of the serving network available to the applications"] }]

/-- The applications in the UE can learn the identifier of the serving network. -/
abbrev servingNetworkIsVisible : Rule (SecurityStep "is registered in a serving network") where
  sources := [⟨"33.501", "5.10.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase servingNetworkIsVisibleCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "makes the identifier of the serving network available to the applications", done := true }
  broken := { roles := ["UE"], deed := "makes the identifier of the serving network available to the applications", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingNetworkIsVisible.watch : Watch servingNetworkIsVisible where read := onOccasion "is registered in a serving network" servingNetworkIsVisibleCases

def usimAccessIsConfigurableCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["lets the user grant or deny access to the USIM without authentication"] }]

/-- The user should be able to grant or deny access to the USIM without authentication, as 33.401 describes it. -/
abbrev usimAccessIsConfigurable : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.10.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase usimAccessIsConfigurableCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "lets the user grant or deny access to the USIM without authentication", done := true }
  broken := { roles := ["UE"], deed := "lets the user grant or deny access to the USIM without authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimAccessIsConfigurable.watch : Watch usimAccessIsConfigurable where read := onOccasion "declares what it supports" usimAccessIsConfigurableCases

/-! ## the gNB and the ng-eNB (33.501 5.3 and 5.4) -/

def gnbSupportsCipheringCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["supports ciphering of user data with the UE", "supports ciphering of RRC signalling"] }]

/-- The gNB supports ciphering of user data with the UE and of RRC signalling. -/
abbrev gnbSupportsCiphering : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.3.2"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbSupportsCipheringCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "supports ciphering of user data with the UE", done := true }
  broken := { roles := ["gNB"], deed := "supports ciphering of user data with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbSupportsCiphering.watch : Watch gnbSupportsCiphering where read := onOccasion "declares what it supports" gnbSupportsCipheringCases

def gnbSupportsIntegrityCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["supports integrity protection of user data with the UE", "supports replay protection of user data with the UE", "supports integrity protection of RRC signalling", "supports replay protection of RRC signalling"] }]

/-- The gNB supports integrity protection and replay protection of user data with the UE and of RRC signalling. -/
abbrev gnbSupportsIntegrity : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.3.3"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbSupportsIntegrityCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "supports integrity protection of user data with the UE", done := true }
  broken := { roles := ["gNB"], deed := "supports integrity protection of user data with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbSupportsIntegrity.watch : Watch gnbSupportsIntegrity where read := onOccasion "declares what it supports" gnbSupportsIntegrityCases

def gnbFollowsThePolicyCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["the policy requires ciphering"], deeds := ["activates ciphering of the user data"] },
   { who := ["gNB"], so := ["the policy requires integrity protection"], deeds := ["activates integrity protection of the user data"] }]

/-- The gNB activates the ciphering and the integrity protection of user data that the security policy of the SMF requires. -/
abbrev gnbFollowsThePolicy : Rule (SecurityStep "receives the security policy of the SMF for user data") where
  sources := [⟨"33.501", "5.3.2"⟩, ⟨"33.501", "5.3.3"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbFollowsThePolicyCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("the policy requires ciphering", true)], deed := "activates ciphering of the user data", done := true }
  broken := { roles := ["gNB"], facts := [("the policy requires ciphering", true)], deed := "activates ciphering of the user data", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbFollowsThePolicy.watch : Watch gnbFollowsThePolicy where read := onOccasion "receives the security policy of the SMF for user data" gnbFollowsThePolicyCases

def gnbActivatesNothingAgainstThePolicyCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["the policy excludes ciphering"], no := ["the policy requires ciphering"], deeds := ["activates ciphering of the user data"] },
   { who := ["gNB"], so := ["the policy excludes integrity protection"], no := ["the policy requires integrity protection"], deeds := ["activates integrity protection of the user data"] }]

/-- The gNB activates no ciphering and no integrity protection of user data that the security policy of the SMF excludes. -/
abbrev gnbActivatesNothingAgainstThePolicy : Rule (SecurityStep "receives the security policy of the SMF for user data") where
  sources := [⟨"33.501", "5.3.2"⟩, ⟨"33.501", "5.3.3"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbActivatesNothingAgainstThePolicyCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("the policy excludes ciphering", true), ("the policy requires ciphering", false)], deed := "activates ciphering of the user data", done := false }
  broken := { roles := ["gNB"], facts := [("the policy excludes ciphering", true), ("the policy requires ciphering", false)], deed := "activates ciphering of the user data", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbActivatesNothingAgainstThePolicy.watch : Watch gnbActivatesNothingAgainstThePolicy where read := onOccasion "receives the security policy of the SMF for user data" gnbActivatesNothingAgainstThePolicyCases

def nullIntegrityIsDisabledCases : List SecurityCase :=
  [{ who := ["gNB", "AMF"], no := ["the regulation requires emergency services without authentication"], deeds := ["has NIA0 disabled"] }]

/-- Where no regulation requires emergency sessions without authentication, the null integrity algorithm is disabled in the gNB and in the AMF. -/
abbrev nullIntegrityIsDisabled : Rule (SecurityStep "is configured for its deployment") where
  sources := [⟨"33.501", "5.3.3"⟩, ⟨"33.501", "5.5.2"⟩]
  strength := .must
  actors := ["gNB", "AMF"]
  applies x := x.inCase nullIntegrityIsDisabledCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("the regulation requires emergency services without authentication", false)], deed := "has NIA0 disabled", done := true }
  broken := { roles := ["gNB"], facts := [("the regulation requires emergency services without authentication", false)], deed := "has NIA0 disabled", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullIntegrityIsDisabled.watch : Watch nullIntegrityIsDisabled where read := onOccasion "is configured for its deployment" nullIntegrityIsDisabledCases

def gnbAuthenticatesItsManagementCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["authenticates the O&M system", "authorises the O&M system"] }]

/-- The gNB authenticates and authorises the O&M system that sets it up or configures it, so that no attacker changes its settings or software, locally or from afar. -/
abbrev gnbAuthenticatesItsManagement : Rule (SecurityStep "is set up or configured by an O&M system") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbAuthenticatesItsManagementCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "authenticates the O&M system", done := true }
  broken := { roles := ["gNB"], deed := "authenticates the O&M system", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbAuthenticatesItsManagement.watch : Watch gnbAuthenticatesItsManagement where read := onOccasion "is set up or configured by an O&M system" gnbAuthenticatesItsManagementCases

def gnbSupportsEnrolmentCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["supports the certificate enrolment of 33.310"] }]

/-- The gNB should support the enrolment of certificates that 33.310 gives for base stations. Its use is the choice of the operator. -/
abbrev gnbSupportsEnrolment : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .should
  actors := ["gNB"]
  applies x := x.inCase gnbSupportsEnrolmentCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "supports the certificate enrolment of 33.310", done := true }
  broken := { roles := ["gNB"], deed := "supports the certificate enrolment of 33.310", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbSupportsEnrolment.watch : Watch gnbSupportsEnrolment where read := onOccasion "declares what it supports" gnbSupportsEnrolmentCases

def gnbManagementTrafficIsProtectedCases : List SecurityCase :=
  [{ who := ["gNB", "O&M system"], deeds := ["protects the confidentiality of the exchange", "protects the integrity of the exchange", "protects the exchange against replay"] }]

/-- What the gNB and the O&M systems exchange is protected in confidentiality, in integrity and against replay. -/
abbrev gnbManagementTrafficIsProtected : Rule (SecurityStep "communicates with an O&M system") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .must
  actors := ["gNB", "O&M system"]
  applies x := x.inCase gnbManagementTrafficIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "protects the confidentiality of the exchange", done := true }
  broken := { roles := ["gNB"], deed := "protects the confidentiality of the exchange", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbManagementTrafficIsProtected.watch : Watch gnbManagementTrafficIsProtected where read := onOccasion "communicates with an O&M system" gnbManagementTrafficIsProtectedCases

def gnbSupportsAssociationsCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["supports security associations with the 5G core", "supports security associations with a trusted O&M domain"] }]

/-- The gNB supports security associations with entities of the 5G core, and with those of an O&M domain that the operator trusts. -/
abbrev gnbSupportsAssociations : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbSupportsAssociationsCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "supports security associations with the 5G core", done := true }
  broken := { roles := ["gNB"], deed := "supports security associations with the 5G core", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbSupportsAssociations.watch : Watch gnbSupportsAssociations where read := onOccasion "declares what it supports" gnbSupportsAssociationsCases

def gnbAssociationsAreMutualCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["authenticates the other end and is authenticated", "follows 33.210 and 33.310"] }]

/-- Both ends of such an association authenticate each other, and it is made as 33.210 and 33.310 say. -/
abbrev gnbAssociationsAreMutual : Rule (SecurityStep "establishes a security association with the core or an O&M domain") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbAssociationsAreMutualCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "authenticates the other end and is authenticated", done := true }
  broken := { roles := ["gNB"], deed := "authenticates the other end and is authenticated", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbAssociationsAreMutual.watch : Watch gnbAssociationsAreMutual where read := onOccasion "establishes a security association with the core or an O&M domain" gnbAssociationsAreMutualCases

def gnbRefusesUnauthorisedChangeCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["the change is authorised"], deeds := ["makes the change"] }]

/-- The gNB makes no change of its software or data that is not authorised. -/
abbrev gnbRefusesUnauthorisedChange : Rule (SecurityStep "is asked to change its software or data") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbRefusesUnauthorisedChangeCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("the change is authorised", false)], deed := "makes the change", done := false }
  broken := { roles := ["gNB"], facts := [("the change is authorised", false)], deed := "makes the change", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbRefusesUnauthorisedChange.watch : Watch gnbRefusesUnauthorisedChange where read := onOccasion "is asked to change its software or data" gnbRefusesUnauthorisedChangeCases

def gnbUsesAuthorisedSoftwareCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["the data or software is authorised"], deeds := ["uses it"] }]

/-- The gNB uses authorised data and software only. -/
abbrev gnbUsesAuthorisedSoftware : Rule (SecurityStep "is about to use data or software") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbUsesAuthorisedSoftwareCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("the data or software is authorised", false)], deed := "uses it", done := false }
  broken := { roles := ["gNB"], facts := [("the data or software is authorised", false)], deed := "uses it", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbUsesAuthorisedSoftware.watch : Watch gnbUsesAuthorisedSoftware where read := onOccasion "is about to use data or software" gnbUsesAuthorisedSoftwareCases

def gnbBootsSecurelyCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["runs the sensitive parts of the boot with its secure environment"] }]

/-- The sensitive parts of the boot of the gNB run with the help of its secure environment. -/
abbrev gnbBootsSecurely : Rule (SecurityStep "boots") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbBootsSecurelyCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "runs the sensitive parts of the boot with its secure environment", done := true }
  broken := { roles := ["gNB"], deed := "runs the sensitive parts of the boot with its secure environment", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbBootsSecurely.watch : Watch gnbBootsSecurely where read := onOccasion "boots" gnbBootsSecurelyCases

def gnbSoftwareTransferIsProtectedCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["has the confidentiality of the transfer protected", "has the integrity of the transfer protected"] }]

/-- The transfer of software to the gNB is protected in confidentiality and in integrity. -/
abbrev gnbSoftwareTransferIsProtected : Rule (SecurityStep "receives software") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbSoftwareTransferIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "has the confidentiality of the transfer protected", done := true }
  broken := { roles := ["gNB"], deed := "has the confidentiality of the transfer protected", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbSoftwareTransferIsProtected.watch : Watch gnbSoftwareTransferIsProtected where read := onOccasion "receives software" gnbSoftwareTransferIsProtectedCases

def gnbVerifiesSoftwareFirstCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["the software was verified"], deeds := ["installs the software"] }]

/-- The gNB installs no update of its software that was not verified before. -/
abbrev gnbVerifiesSoftwareFirst : Rule (SecurityStep "has new software to install") where
  sources := [⟨"33.501", "5.3.4"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbVerifiesSoftwareFirstCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("the software was verified", false)], deed := "installs the software", done := false }
  broken := { roles := ["gNB"], facts := [("the software was verified", false)], deed := "installs the software", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbVerifiesSoftwareFirst.watch : Watch gnbVerifiesSoftwareFirst where read := onOccasion "has new software to install" gnbVerifiesSoftwareFirstCases

def gnbClearDataIsProtectedCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it is keys"], deeds := ["is protected from physical attacks"] },
   { who := ["gNB"], so := ["it is user plane data"], deeds := ["is protected from physical attacks"] },
   { who := ["gNB"], so := ["it is control plane data"], deeds := ["is protected from physical attacks"] }]

/-- A part of a gNB that stores or processes keys, user plane data or control plane data in the clear is protected from physical attacks. -/
abbrev gnbClearDataIsProtected : Rule (SecurityStep "stores or processes sensitive data in the clear") where
  sources := [⟨"33.501", "5.3.5"⟩, ⟨"33.501", "5.3.6"⟩, ⟨"33.501", "5.3.7"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbClearDataIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it is keys", true)], deed := "is protected from physical attacks", done := true }
  broken := { roles := ["gNB"], facts := [("it is keys", true)], deed := "is protected from physical attacks", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbClearDataIsProtected.watch : Watch gnbClearDataIsProtected where read := onOccasion "stores or processes sensitive data in the clear" gnbClearDataIsProtectedCases

def gnbClearDataIsInTheSecureEnvironmentCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it is keys"], no := ["the whole entity stands in a physically secure place"], deeds := ["stores and processes it in a secure environment"] },
   { who := ["gNB"], so := ["it is user plane data"], no := ["the whole entity stands in a physically secure place"], deeds := ["stores and processes it in a secure environment"] },
   { who := ["gNB"], so := ["it is control plane data"], no := ["the whole entity stands in a physically secure place"], deeds := ["stores and processes it in a secure environment"] }]

/-- Unless the whole entity stands in a place that is physically secure, such keys and data are stored and processed in the clear in a secure environment only. The comma after "If not" in the text makes it ambiguous; this is the reading under which the sentence says something. -/
abbrev gnbClearDataIsInTheSecureEnvironment : Rule (SecurityStep "stores or processes sensitive data in the clear") where
  sources := [⟨"33.501", "5.3.5"⟩, ⟨"33.501", "5.3.6"⟩, ⟨"33.501", "5.3.7"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbClearDataIsInTheSecureEnvironmentCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it is keys", true), ("the whole entity stands in a physically secure place", false)], deed := "stores and processes it in a secure environment", done := true }
  broken := { roles := ["gNB"], facts := [("it is keys", true), ("the whole entity stands in a physically secure place", false)], deed := "stores and processes it in a secure environment", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbClearDataIsInTheSecureEnvironment.watch : Watch gnbClearDataIsInTheSecureEnvironment where read := onOccasion "stores or processes sensitive data in the clear" gnbClearDataIsInTheSecureEnvironmentCases

def gnbKeysStayInTheSecureEnvironmentCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["a 3GPP specification provides for the key to leave"], deeds := ["lets a key leave the secure environment"] }]

/-- A key stored in the secure environment of any part of the gNB does not leave it, except as the 3GPP specifications provide. -/
abbrev gnbKeysStayInTheSecureEnvironment : Rule (SecurityStep "holds keys in a secure environment") where
  sources := [⟨"33.501", "5.3.5"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbKeysStayInTheSecureEnvironmentCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("a 3GPP specification provides for the key to leave", false)], deed := "lets a key leave the secure environment", done := false }
  broken := { roles := ["gNB"], facts := [("a 3GPP specification provides for the key to leave", false)], deed := "lets a key leave the secure environment", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbKeysStayInTheSecureEnvironment.watch : Watch gnbKeysStayInTheSecureEnvironment where read := onOccasion "holds keys in a secure environment" gnbKeysStayInTheSecureEnvironmentCases

def secureEnvironmentSupportsCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["has a secure environment that stores sensitive data safely", "has a secure environment that executes sensitive functions", "has a secure environment that executes the sensitive parts of the boot"] }]

/-- The secure environment of the gNB supports the safe storage of sensitive data, the execution of sensitive functions, and that of the sensitive parts of the boot. -/
abbrev secureEnvironmentSupports : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.3.8"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase secureEnvironmentSupportsCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "has a secure environment that stores sensitive data safely", done := true }
  broken := { roles := ["gNB"], deed := "has a secure environment that stores sensitive data safely", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secureEnvironmentSupports.watch : Watch secureEnvironmentSupports where read := onOccasion "declares what it supports" secureEnvironmentSupportsCases

def secureEnvironmentKeepsItsIntegrityCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["assures the integrity of the secure environment"] }]

/-- The integrity of the secure environment is assured. -/
abbrev secureEnvironmentKeepsItsIntegrity : Rule (SecurityStep "runs its secure environment") where
  sources := [⟨"33.501", "5.3.8"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase secureEnvironmentKeepsItsIntegrityCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "assures the integrity of the secure environment", done := true }
  broken := { roles := ["gNB"], deed := "assures the integrity of the secure environment", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secureEnvironmentKeepsItsIntegrity.watch : Watch secureEnvironmentKeepsItsIntegrity where read := onOccasion "runs its secure environment" secureEnvironmentKeepsItsIntegrityCases

def secureEnvironmentIsClosedCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["the access is authorised"], deeds := ["grants the access"] }]

/-- Only an authorised access is granted, to the data stored or used in the secure environment and to the functions that run in it. -/
abbrev secureEnvironmentIsClosed : Rule (SecurityStep "is asked for access to its secure environment") where
  sources := [⟨"33.501", "5.3.8"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase secureEnvironmentIsClosedCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("the access is authorised", false)], deed := "grants the access", done := false }
  broken := { roles := ["gNB"], facts := [("the access is authorised", false)], deed := "grants the access", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secureEnvironmentIsClosed.watch : Watch secureEnvironmentIsClosed where read := onOccasion "is asked for access to its secure environment" secureEnvironmentIsClosedCases

def f1SupportsProtectionCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["its DU and its CU are split"], deeds := ["supports confidentiality, integrity and replay protection on F1-C", "supports confidentiality, integrity and replay protection on F1-U"] }]

/-- A gNB whose DU and CU are split supports confidentiality, integrity and replay protection on F1-C, and the same for the user plane on F1-U. -/
abbrev f1SupportsProtection : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.3.9"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase f1SupportsProtectionCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("its DU and its CU are split", true)], deed := "supports confidentiality, integrity and replay protection on F1-C", done := true }
  broken := { roles := ["gNB"], facts := [("its DU and its CU are split", true)], deed := "supports confidentiality, integrity and replay protection on F1-C", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SupportsProtection.watch : Watch f1SupportsProtection where read := onOccasion "declares what it supports" f1SupportsProtectionCases

def f1ManagementIsProtectedCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it is management traffic"], deeds := ["protects its confidentiality", "protects its integrity", "protects it against replay"] }]

/-- All management traffic between the DU and the CU is protected in confidentiality, in integrity and against replay. -/
abbrev f1ManagementIsProtected : Rule (SecurityStep "sends traffic between its DU and its CU") where
  sources := [⟨"33.501", "5.3.9"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase f1ManagementIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it is management traffic", true)], deed := "protects its confidentiality", done := true }
  broken := { roles := ["gNB"], facts := [("it is management traffic", true)], deed := "protects its confidentiality", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1ManagementIsProtected.watch : Watch f1ManagementIsProtected where read := onOccasion "sends traffic between its DU and its CU" f1ManagementIsProtectedCases

def f1SignallingIsApartFromUserPlaneCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it is F1-C traffic"], deeds := ["protects it independently of the F1-U traffic"] },
   { who := ["gNB"], so := ["it is management traffic"], deeds := ["protects it independently of the F1-U traffic"] }]

/-- The protection of F1-C and of management traffic does not depend on that of F1-U. -/
abbrev f1SignallingIsApartFromUserPlane : Rule (SecurityStep "sends traffic between its DU and its CU") where
  sources := [⟨"33.501", "5.3.9"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase f1SignallingIsApartFromUserPlaneCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it is F1-C traffic", true)], deed := "protects it independently of the F1-U traffic", done := true }
  broken := { roles := ["gNB"], facts := [("it is F1-C traffic", true)], deed := "protects it independently of the F1-U traffic", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SignallingIsApartFromUserPlane.watch : Watch f1SignallingIsApartFromUserPlane where read := onOccasion "sends traffic between its DU and its CU" f1SignallingIsApartFromUserPlaneCases

def e1IsProtectedCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["protects its confidentiality", "protects its integrity", "protects it against replay"] }]

/-- The E1 interface of a split gNB is protected in confidentiality, in integrity and against replay. -/
abbrev e1IsProtected : Rule (SecurityStep "sends traffic between its CU-CP and its CU-UP") where
  sources := [⟨"33.501", "5.3.10"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase e1IsProtectedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "protects its confidentiality", done := true }
  broken := { roles := ["gNB"], deed := "protects its confidentiality", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def e1IsProtected.watch : Watch e1IsProtected where read := onOccasion "sends traffic between its CU-CP and its CU-UP" e1IsProtectedCases

def ngEnbSupportsIntegrityCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["meets the security requirements of 33.401 for an eNB", "supports integrity protection with the UE over Uu"] }]

/-- The ng-eNB meets what 33.401 asks of an eNB, and supports integrity protection with the UE over Uu besides. -/
abbrev ngEnbSupportsIntegrity : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.4"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase ngEnbSupportsIntegrityCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "meets the security requirements of 33.401 for an eNB", done := true }
  broken := { roles := ["ng-eNB"], deed := "meets the security requirements of 33.401 for an eNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbSupportsIntegrity.watch : Watch ngEnbSupportsIntegrity where read := onOccasion "declares what it supports" ngEnbSupportsIntegrityCases

end FiveG.Security
