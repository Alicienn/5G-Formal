import FiveG.Security.Events

/-! What 33.501 asks in general (5.1, 5.11), and of the UE, the gNB and the AMF for the protection of traffic (5.2.1 to 5.2.3, 5.3.2, 5.3.3, 5.5.1, 5.5.2).
A node that says what it supports does so on the occasion "declares what it supports": a deed `supports X` is then true of the product, not of one call. The algorithms have an occasion of their own, "tells its algorithms", because the UE security capability of a REGISTRATION REQUEST shows them.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## general requirements (33.501 5.1 and 5.11) -/

def weakerProtectionIsNotAcceptedCases : List SecurityCase :=
  [{ who := ["UE", "AMF", "gNB", "ng-eNB"], so := ["the indication was altered on the way"], deeds := ["keeps to the protection that both sides support"] }]

/-- When what one side says of its security features was altered on the way, the other side does not go on with the weaker protection that this leads to: no bidding down, for the UE as for the network. How it is noticed is left to the procedures. -/
abbrev weakerProtectionIsNotAccepted : Rule (SecurityStep "is told which security features the other side supports") where
  sources := [⟨"33.501", "5.1.1"⟩, ⟨"33.501", "5.11.2"⟩]
  strength := .must
  actors := ["UE", "AMF", "gNB", "ng-eNB"]
  applies x := x.inCase weakerProtectionIsNotAcceptedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the indication was altered on the way", true)], deed := "keeps to the protection that both sides support", done := true }
  broken := { roles := ["UE"], facts := [("the indication was altered on the way", true)], deed := "keeps to the protection that both sides support", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def weakerProtectionIsNotAccepted.watch : Watch weakerProtectionIsNotAccepted where read := onOccasion "is told which security features the other side supports" weakerProtectionIsNotAcceptedCases

def subscriberIsAuthenticatedCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["has authenticated the SUPI of the UE"] }]

/-- What the serving network has authenticated, at the end of authentication and key agreement with a UE, is its SUPI. -/
abbrev subscriberIsAuthenticated : Rule (SecurityStep "finishes the authentication of a UE with success") where
  sources := [⟨"33.501", "5.1.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase subscriberIsAuthenticatedCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "has authenticated the SUPI of the UE", done := true }
  broken := { roles := ["SEAF"], deed := "has authenticated the SUPI of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriberIsAuthenticated.watch : Watch subscriberIsAuthenticated where read := onOccasion "finishes the authentication of a UE with success" subscriberIsAuthenticatedCases

def servingNetworkIsAuthenticatedByKeysCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["uses keys that depend on the identifier of the serving network"] }]

/-- The UE authenticates the identifier of its serving network implicitly: the keys that it goes on to use with success depend on this identifier. It says nothing of one AMF in particular. -/
abbrev servingNetworkIsAuthenticatedByKeys : Rule (SecurityStep "uses the keys that come from an authentication") where
  sources := [⟨"33.501", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase servingNetworkIsAuthenticatedByKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses keys that depend on the identifier of the serving network", done := true }
  broken := { roles := ["UE"], deed := "uses keys that depend on the identifier of the serving network", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingNetworkIsAuthenticatedByKeys.watch : Watch servingNetworkIsAuthenticatedByKeys where read := onOccasion "uses the keys that come from an authentication" servingNetworkIsAuthenticatedByKeysCases

def ueIsAuthorisedCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the service is an emergency service without authentication"], deeds := ["authorised the UE with the subscription profile of its home network", "based the authorisation on the authenticated SUPI"] }]

/-- The serving network authorises the UE with the subscription profile that it got from the home network, and on the ground of the SUPI that was authenticated. Emergency services without authentication are apart. -/
abbrev ueIsAuthorised : Rule (SecurityStep "gives service to a UE") where
  sources := [⟨"33.501", "5.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ueIsAuthorisedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the service is an emergency service without authentication", false)], deed := "authorised the UE with the subscription profile of its home network", done := true }
  broken := { roles := ["AMF"], facts := [("the service is an emergency service without authentication", false)], deed := "authorised the UE with the subscription profile of its home network", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIsAuthorised.watch : Watch ueIsAuthorised where read := onOccasion "gives service to a UE" ueIsAuthorisedCases

def unauthorisedServingNetworkGetsNoSuccessCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the home network authorises the serving network"], deeds := ["gives a successful result"] }]

/-- An authentication that succeeds assures the UE that its home network authorises the serving network. So it does not succeed for a serving network that the home network does not authorise. -/
abbrev unauthorisedServingNetworkGetsNoSuccess : Rule (SecurityStep "ends an authentication for a serving network") where
  sources := [⟨"33.501", "5.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase unauthorisedServingNetworkGetsNoSuccessCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the home network authorises the serving network", false)], deed := "gives a successful result", done := false }
  broken := { roles := ["AUSF"], facts := [("the home network authorises the serving network", false)], deed := "gives a successful result", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorisedServingNetworkGetsNoSuccess.watch : Watch unauthorisedServingNetworkGetsNoSuccess where read := onOccasion "ends an authentication for a serving network" unauthorisedServingNetworkGetsNoSuccessCases

def unauthorisedAccessNetworkGetsNoKeysCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the serving network authorises the access network"], deeds := ["gives the access network the keys for the UE"] }]

/-- An access network whose security with the UE is established is one that the serving network authorises, whatever its type. So the AMF gives no key for it to an access network that is not authorised. -/
abbrev unauthorisedAccessNetworkGetsNoKeys : Rule (SecurityStep "is to set up the security of an access network for a UE") where
  sources := [⟨"33.501", "5.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unauthorisedAccessNetworkGetsNoKeysCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the serving network authorises the access network", false)], deed := "gives the access network the keys for the UE", done := false }
  broken := { roles := ["AMF"], facts := [("the serving network authorises the access network", false)], deed := "gives the access network the keys for the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorisedAccessNetworkGetsNoKeys.watch : Watch unauthorisedAccessNetworkGetsNoKeys where read := onOccasion "is to set up the security of an access network for a UE" unauthorisedAccessNetworkGetsNoKeysCases

def unauthenticatedEmergencyIsSupportedCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["supports access to emergency services without authentication"] },
   { who := ["AMF"], so := ["the regulation requires emergency services without authentication"], no := ["the regulation forbids emergency services without authentication"], deeds := ["supports emergency services without authentication"] }]

/-- Each ME supports access to emergency services without authentication; a serving network does where the regulation requires it. -/
abbrev unauthenticatedEmergencyIsSupported : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.1.2"⟩]
  strength := .must
  actors := ["ME", "UE", "AMF"]
  applies x := x.inCase unauthenticatedEmergencyIsSupportedCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "supports access to emergency services without authentication", done := true }
  broken := { roles := ["ME"], deed := "supports access to emergency services without authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthenticatedEmergencyIsSupported.watch : Watch unauthenticatedEmergencyIsSupported where read := onOccasion "declares what it supports" unauthenticatedEmergencyIsSupportedCases

def unauthenticatedEmergencyIsNotSupportedWhereForbiddenCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the regulation forbids emergency services without authentication"], no := ["the regulation requires emergency services without authentication"], deeds := ["supports emergency services without authentication"] }]

/-- A serving network of a region that forbids emergency services without authentication does not support them. -/
abbrev unauthenticatedEmergencyIsNotSupportedWhereForbidden : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unauthenticatedEmergencyIsNotSupportedWhereForbiddenCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the regulation forbids emergency services without authentication", true), ("the regulation requires emergency services without authentication", false)], deed := "supports emergency services without authentication", done := false }
  broken := { roles := ["AMF"], facts := [("the regulation forbids emergency services without authentication", true), ("the regulation requires emergency services without authentication", false)], deed := "supports emergency services without authentication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthenticatedEmergencyIsNotSupportedWhereForbidden.watch : Watch unauthenticatedEmergencyIsNotSupportedWhereForbidden where read := onOccasion "declares what it supports" unauthenticatedEmergencyIsNotSupportedWhereForbiddenCases

def keyLengthsAreSupportedCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["supports AS algorithms with keys of 128 bits", "carries keys of 256 bits on its network interfaces"] },
   { who := ["AMF"], deeds := ["supports NAS algorithms with keys of 128 bits"] },
   { who := ["NF"], deeds := ["carries keys of 256 bits on its network interfaces"] }]

/-- The AS algorithms of the NG-RAN and the NAS algorithms of the 5GC can use keys of 128 bits, and the network interfaces can carry keys of 256 bits. -/
abbrev keyLengthsAreSupported : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.1.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB", "AMF", "NF"]
  applies x := x.inCase keyLengthsAreSupportedCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "supports AS algorithms with keys of 128 bits", done := true }
  broken := { roles := ["NG-RAN"], deed := "supports AS algorithms with keys of 128 bits", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyLengthsAreSupported.watch : Watch keyLengthsAreSupported where read := onOccasion "declares what it supports" keyLengthsAreSupportedCases

def protectionKeysDependOnTheAlgorithmCases : List SecurityCase :=
  [{ who := ["ME", "NG-RAN", "AMF"], deeds := ["makes the key depend on its algorithm"] }]

/-- A key that protects user plane, NAS or AS traffic depends on the algorithm that it is used with. -/
abbrev protectionKeysDependOnTheAlgorithm : Rule (SecurityStep "derives a key that protects user data, NAS or AS signalling") where
  sources := [⟨"33.501", "5.1.3"⟩]
  strength := .must
  actors := ["ME", "UE", "NG-RAN", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase protectionKeysDependOnTheAlgorithmCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "makes the key depend on its algorithm", done := true }
  broken := { roles := ["ME"], deed := "makes the key depend on its algorithm", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionKeysDependOnTheAlgorithm.watch : Watch protectionKeysDependOnTheAlgorithm where read := onOccasion "derives a key that protects user data, NAS or AS signalling" protectionKeysDependOnTheAlgorithmCases

def algorithmHasItsIdentifierCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "AMF"], so := ["the algorithm is NEA0"], deeds := ["writes 0000"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NEA1"], deeds := ["writes 0001"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NEA2"], deeds := ["writes 0010"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NEA3"], deeds := ["writes 0011"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is NIA0"], deeds := ["writes 0000"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NIA1"], deeds := ["writes 0001"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NIA2"], deeds := ["writes 0010"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NIA3"], deeds := ["writes 0011"] }]

/-- The four bits that name each ciphering algorithm and each integrity algorithm, for 5G NAS and New Radio. E-UTRA connected to the 5GC has the identifiers of 33.401. -/
abbrev algorithmHasItsIdentifier : Rule (SecurityStep "writes the identifier of an algorithm of NAS or New Radio") where
  sources := [⟨"33.501", "5.11.1.1"⟩, ⟨"33.501", "5.11.1.2"⟩]
  strength := .must
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase algorithmHasItsIdentifierCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the algorithm is NEA0", true)], deed := "writes 0000", done := true }
  broken := { roles := ["UE"], facts := [("the algorithm is NEA0", true)], deed := "writes 0000", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmHasItsIdentifier.watch : Watch algorithmHasItsIdentifier where read := onOccasion "writes the identifier of an algorithm of NAS or New Radio" algorithmHasItsIdentifierCases

def algorithmHasNoOtherIdentifierCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "AMF"], no := ["the algorithm is NEA0", "the algorithm is NIA0"], deeds := ["writes 0000"] },
   { who := ["UE", "gNB", "AMF"], no := ["the algorithm is 128-NEA1", "the algorithm is 128-NIA1"], deeds := ["writes 0001"] },
   { who := ["UE", "gNB", "AMF"], no := ["the algorithm is 128-NEA2", "the algorithm is 128-NIA2"], deeds := ["writes 0010"] },
   { who := ["UE", "gNB", "AMF"], no := ["the algorithm is 128-NEA3", "the algorithm is 128-NIA3"], deeds := ["writes 0011"] }]

/-- Each of these four identifiers is for its own two algorithms, one of ciphering and one of integrity: no other algorithm is named by it. -/
abbrev algorithmHasNoOtherIdentifier : Rule (SecurityStep "writes the identifier of an algorithm of NAS or New Radio") where
  sources := [⟨"33.501", "5.11.1.1"⟩, ⟨"33.501", "5.11.1.2"⟩]
  strength := .must
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase algorithmHasNoOtherIdentifierCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the algorithm is NEA0", false), ("the algorithm is NIA0", false)], deed := "writes 0000", done := false }
  broken := { roles := ["UE"], facts := [("the algorithm is NEA0", false), ("the algorithm is NIA0", false)], deed := "writes 0000", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmHasNoOtherIdentifier.watch : Watch algorithmHasNoOtherIdentifier where read := onOccasion "writes the identifier of an algorithm of NAS or New Radio" algorithmHasNoOtherIdentifierCases

def algorithmsAreBuiltOnTheirCipherCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "AMF"], so := ["the algorithm is NEA0"], deeds := ["applies null ciphering"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NEA1"], deeds := ["runs SNOW 3G with 128 bits"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NEA2"], deeds := ["runs AES with 128 bits in CTR mode"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NEA3"], deeds := ["runs ZUC with 128 bits"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is NIA0"], deeds := ["applies null integrity protection"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NIA1"], deeds := ["runs SNOW 3G with 128 bits"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NIA2"], deeds := ["runs AES with 128 bits in CMAC mode"] },
   { who := ["UE", "gNB", "AMF"], so := ["the algorithm is 128-NIA3"], deeds := ["runs ZUC with 128 bits"] }]

/-- What each algorithm computes: nothing for the null ones; SNOW 3G, AES in counter mode and ZUC for ciphering; SNOW 3G, AES in CMAC mode and ZUC for integrity, all with 128 bits. -/
abbrev algorithmsAreBuiltOnTheirCipher : Rule (SecurityStep "runs an algorithm of NAS or New Radio") where
  sources := [⟨"33.501", "5.11.1.1"⟩, ⟨"33.501", "5.11.1.2"⟩]
  strength := .must
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase algorithmsAreBuiltOnTheirCipherCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the algorithm is NEA0", true)], deed := "applies null ciphering", done := true }
  broken := { roles := ["UE"], facts := [("the algorithm is NEA0", true)], deed := "applies null ciphering", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmsAreBuiltOnTheirCipher.watch : Watch algorithmsAreBuiltOnTheirCipher where read := onOccasion "runs an algorithm of NAS or New Radio" algorithmsAreBuiltOnTheirCipherCases

def connectedUeHasAgreedAlgorithmsCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["the UE is served by a gNB"], deeds := ["has agreed on the ciphering and the integrity algorithm of RRC and user plane"] },
   { who := ["UE", "ng-eNB"], so := ["the UE is served by an ng-eNB"], deeds := ["has agreed on the ciphering and the integrity algorithm of RRC and user plane"] },
   { who := ["UE", "AMF"], deeds := ["has agreed on the ciphering and the integrity algorithm of NAS"] }]

/-- A UE in RRC_CONNECTED and its serving network have agreed on algorithms for ciphering and for integrity: those of RRC and the user plane with the gNB or the ng-eNB that serves it, those of NAS with the AMF. The text gives no delay for the time before security is set up. -/
abbrev connectedUeHasAgreedAlgorithms : Rule (SecurityStep "has a UE in RRC_CONNECTED") where
  sources := [⟨"33.501", "5.11.2"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase connectedUeHasAgreedAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the UE is served by a gNB", true)], deed := "has agreed on the ciphering and the integrity algorithm of RRC and user plane", done := true }
  broken := { roles := ["UE"], facts := [("the UE is served by a gNB", true)], deed := "has agreed on the ciphering and the integrity algorithm of RRC and user plane", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectedUeHasAgreedAlgorithms.watch : Watch connectedUeHasAgreedAlgorithms where read := onOccasion "has a UE in RRC_CONNECTED" connectedUeHasAgreedAlgorithmsCases

def selectedAlgorithmFitsUeAndConfigurationCases : List SecurityCase :=
  [{ who := ["gNB", "ng-eNB", "AMF"], deeds := ["selects an algorithm that the UE does not support", "selects an algorithm outside its configured list"] }]

/-- The serving network chooses among the algorithms that the security capabilities of the UE hold and that the list configured in the node in service allows: none outside one or the other. -/
abbrev selectedAlgorithmFitsUeAndConfiguration : Rule (SecurityStep "selects the algorithms for a UE") where
  sources := [⟨"33.501", "5.11.2"⟩]
  strength := .must
  actors := ["gNB", "ng-eNB", "AMF"]
  applies x := x.inCase selectedAlgorithmFitsUeAndConfigurationCases
  demands x := x.done = false
  respected := { roles := ["gNB"], deed := "selects an algorithm that the UE does not support", done := false }
  broken := { roles := ["gNB"], deed := "selects an algorithm that the UE does not support", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedAlgorithmFitsUeAndConfiguration.watch : Watch selectedAlgorithmFitsUeAndConfiguration where read := onOccasion "selects the algorithms for a UE" selectedAlgorithmFitsUeAndConfigurationCases

def capabilitiesCoverEachLevelCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["gives its NR algorithms for NAS", "gives its NR algorithms for the AS"] },
   { who := ["UE"], so := ["it supports E-UTRA connected to the 5GC"], deeds := ["gives its LTE algorithms for the AS"] }]

/-- The security capabilities of the UE hold its NR algorithms for NAS and for the AS, and its LTE algorithms for the AS if it supports E-UTRA connected to the 5GC. -/
abbrev capabilitiesCoverEachLevel : Rule (SecurityStep "tells the network its security capabilities") where
  sources := [⟨"33.501", "5.11.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesCoverEachLevelCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "gives its NR algorithms for NAS", done := true }
  broken := { roles := ["UE"], deed := "gives its NR algorithms for NAS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesCoverEachLevel.watch : Watch capabilitiesCoverEachLevel where read := onOccasion "tells the network its security capabilities" capabilitiesCoverEachLevelCases

def selectionIsToldUnderIntegrityCases : List SecurityCase :=
  [{ who := ["gNB", "ng-eNB", "AMF"], deeds := ["protects the integrity of what it tells"] }]

/-- Each selected algorithm is told to the UE in a way that lets the UE see any manipulation of the choice. -/
abbrev selectionIsToldUnderIntegrity : Rule (SecurityStep "tells the UE an algorithm that it selected") where
  sources := [⟨"33.501", "5.11.2"⟩]
  strength := .must
  actors := ["gNB", "ng-eNB", "AMF"]
  applies x := x.inCase selectionIsToldUnderIntegrityCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "protects the integrity of what it tells", done := true }
  broken := { roles := ["gNB"], deed := "protects the integrity of what it tells", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionIsToldUnderIntegrity.watch : Watch selectionIsToldUnderIntegrity where read := onOccasion "tells the UE an algorithm that it selected" selectionIsToldUnderIntegrityCases

def asAndNasAlgorithmsMayDifferCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN", "AMF"], deeds := ["supports AS algorithms that differ from the NAS algorithms"] }]

/-- At one moment the algorithms of the AS can be others than those of NAS. -/
abbrev asAndNasAlgorithmsMayDiffer : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.11.2"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase asAndNasAlgorithmsMayDifferCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "supports AS algorithms that differ from the NAS algorithms", done := true }
  broken := { roles := ["UE"], deed := "supports AS algorithms that differ from the NAS algorithms", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asAndNasAlgorithmsMayDiffer.watch : Watch asAndNasAlgorithmsMayDiffer where read := onOccasion "declares what it supports" asAndNasAlgorithmsMayDifferCases

/-! ## the UE protects its traffic (33.501 5.2.1 to 5.2.3, with the gNB and the AMF) -/

def ueSupportsNgEnbProtectionCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it supports E-UTRA connected to the 5GC"], deeds := ["supports with the ng-eNB the ciphering and integrity protection of 33.401", "supports integrity protection with the ng-eNB over Uu"] }]

/-- A UE that supports E-UTRA connected to the 5GC supports with the ng-eNB what 33.401 asks for with an eNB, and integrity protection over Uu besides. -/
abbrev ueSupportsNgEnbProtection : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSupportsNgEnbProtectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it supports E-UTRA connected to the 5GC", true)], deed := "supports with the ng-eNB the ciphering and integrity protection of 33.401", done := true }
  broken := { roles := ["UE"], facts := [("it supports E-UTRA connected to the 5GC", true)], deed := "supports with the ng-eNB the ciphering and integrity protection of 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSupportsNgEnbProtection.watch : Watch ueSupportsNgEnbProtection where read := onOccasion "declares what it supports" ueSupportsNgEnbProtectionCases

def ueTellsNgEnbIntegrityCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it supports E-UTRA connected to the 5GC"], deeds := ["tells that it supports integrity protection with the ng-eNB"] }]

/-- A UE that supports E-UTRA connected to the 5GC says that it supports integrity protection with the ng-eNB. -/
abbrev ueTellsNgEnbIntegrity : Rule (SecurityStep "tells the network its security capabilities") where
  sources := [⟨"33.501", "5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueTellsNgEnbIntegrityCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it supports E-UTRA connected to the 5GC", true)], deed := "tells that it supports integrity protection with the ng-eNB", done := true }
  broken := { roles := ["UE"], facts := [("it supports E-UTRA connected to the 5GC", true)], deed := "tells that it supports integrity protection with the ng-eNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueTellsNgEnbIntegrity.watch : Watch ueTellsNgEnbIntegrity where read := onOccasion "tells the network its security capabilities" ueTellsNgEnbIntegrityCases

def peiIsStoredSafelyCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["keeps the integrity of the stored PEI"] }]

/-- The PEI is stored in the UE so that nobody can alter it. -/
abbrev peiIsStoredSafely : Rule (SecurityStep "stores its PEI") where
  sources := [⟨"33.501", "5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase peiIsStoredSafelyCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "keeps the integrity of the stored PEI", done := true }
  broken := { roles := ["UE"], deed := "keeps the integrity of the stored PEI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiIsStoredSafely.watch : Watch peiIsStoredSafely where read := onOccasion "stores its PEI" peiIsStoredSafelyCases

def ueSupportsCipheringCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["supports ciphering of user data with the gNB", "supports ciphering of RRC signalling", "supports ciphering of NAS signalling"] }]

/-- The UE supports ciphering of user data with the gNB, of RRC signalling and of NAS signalling. -/
abbrev ueSupportsCiphering : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSupportsCipheringCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "supports ciphering of user data with the gNB", done := true }
  broken := { roles := ["UE"], deed := "supports ciphering of user data with the gNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSupportsCiphering.watch : Watch ueSupportsCiphering where read := onOccasion "declares what it supports" ueSupportsCipheringCases

def ueSupportsIntegrityCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["supports integrity protection of user data with the gNB", "supports integrity protection of user data at its highest data rate", "supports replay protection of user data with the gNB", "supports integrity protection of RRC signalling", "supports replay protection of RRC signalling", "supports integrity protection of NAS signalling", "supports replay protection of NAS signalling"] }]

/-- The UE supports integrity protection and replay protection of user data with the gNB, of RRC signalling and of NAS signalling; for user data at any rate, up to the highest that it supports. -/
abbrev ueSupportsIntegrity : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSupportsIntegrityCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "supports integrity protection of user data with the gNB", done := true }
  broken := { roles := ["UE"], deed := "supports integrity protection of user data with the gNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSupportsIntegrity.watch : Watch ueSupportsIntegrity where read := onOccasion "declares what it supports" ueSupportsIntegrityCases

def ueActivatesUserPlaneProtectionCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the gNB indicates ciphering"], deeds := ["ciphers the user data"] },
   { who := ["UE"], so := ["the gNB indicates integrity protection"], deeds := ["protects the integrity of the user data"] }]

/-- The UE activates the ciphering and the integrity protection of user data that the gNB indicates. -/
abbrev ueActivatesUserPlaneProtection : Rule (SecurityStep "is told by the gNB how to protect user data") where
  sources := [⟨"33.501", "5.2.2"⟩, ⟨"33.501", "5.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueActivatesUserPlaneProtectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the gNB indicates ciphering", true)], deed := "ciphers the user data", done := true }
  broken := { roles := ["UE"], facts := [("the gNB indicates ciphering", true)], deed := "ciphers the user data", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueActivatesUserPlaneProtection.watch : Watch ueActivatesUserPlaneProtection where read := onOccasion "is told by the gNB how to protect user data" ueActivatesUserPlaneProtectionCases

def ueActivatesNoOtherUserPlaneProtectionCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the gNB indicates ciphering"], deeds := ["ciphers the user data"] },
   { who := ["UE"], no := ["the gNB indicates integrity protection"], deeds := ["protects the integrity of the user data"] }]

/-- The UE acts on the indication of the gNB: it does not activate for user data a protection that the gNB indicates to be off. -/
abbrev ueActivatesNoOtherUserPlaneProtection : Rule (SecurityStep "is told by the gNB how to protect user data") where
  sources := [⟨"33.501", "5.2.2"⟩, ⟨"33.501", "5.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueActivatesNoOtherUserPlaneProtectionCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the gNB indicates ciphering", false)], deed := "ciphers the user data", done := false }
  broken := { roles := ["UE"], facts := [("the gNB indicates ciphering", false)], deed := "ciphers the user data", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueActivatesNoOtherUserPlaneProtection.watch : Watch ueActivatesNoOtherUserPlaneProtection where read := onOccasion "is told by the gNB how to protect user data" ueActivatesNoOtherUserPlaneProtectionCases

def cipheringAlgorithmsAreImplementedCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "AMF"], deeds := ["implements NEA0", "implements 128-NEA1", "implements 128-NEA2"] }]

/-- The UE, the gNB and the AMF have the null ciphering algorithm and those on SNOW 3G and on AES. -/
abbrev cipheringAlgorithmsAreImplemented : Rule (SecurityStep "tells its algorithms") where
  sources := [⟨"33.501", "5.2.2"⟩, ⟨"33.501", "5.3.2"⟩, ⟨"33.501", "5.5.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase cipheringAlgorithmsAreImplementedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "implements NEA0", done := true }
  broken := { roles := ["UE"], deed := "implements NEA0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cipheringAlgorithmsAreImplemented.watch : Watch cipheringAlgorithmsAreImplemented where read := onOccasion "tells its algorithms" cipheringAlgorithmsAreImplementedCases

def zucCipheringMayBeImplementedCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "AMF"], deeds := ["implements 128-NEA3"] }]

/-- The UE, the gNB and the AMF may have the ciphering algorithm on ZUC. -/
abbrev zucCipheringMayBeImplemented : Rule (SecurityStep "tells its algorithms") where
  sources := [⟨"33.501", "5.2.2"⟩, ⟨"33.501", "5.3.2"⟩, ⟨"33.501", "5.5.1"⟩]
  strength := .may
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase zucCipheringMayBeImplementedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "implements 128-NEA3", done := true }
  broken := { roles := ["UE"], deed := "implements 128-NEA3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zucCipheringMayBeImplemented.watch : Watch zucCipheringMayBeImplemented where read := onOccasion "tells its algorithms" zucCipheringMayBeImplementedCases

def integrityAlgorithmsAreImplementedCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "AMF"], deeds := ["implements NIA0", "implements 128-NIA1", "implements 128-NIA2"] }]

/-- The UE, the gNB and the AMF have the null integrity algorithm and those on SNOW 3G and on AES; the UE has the null one for NAS and for RRC signalling. -/
abbrev integrityAlgorithmsAreImplemented : Rule (SecurityStep "tells its algorithms") where
  sources := [⟨"33.501", "5.2.3"⟩, ⟨"33.501", "5.3.3"⟩, ⟨"33.501", "5.5.2"⟩]
  strength := .must
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase integrityAlgorithmsAreImplementedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "implements NIA0", done := true }
  broken := { roles := ["UE"], deed := "implements NIA0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def integrityAlgorithmsAreImplemented.watch : Watch integrityAlgorithmsAreImplemented where read := onOccasion "tells its algorithms" integrityAlgorithmsAreImplementedCases

def zucIntegrityMayBeImplementedCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "AMF"], deeds := ["implements 128-NIA3"] }]

/-- The UE, the gNB and the AMF may have the integrity algorithm on ZUC. -/
abbrev zucIntegrityMayBeImplemented : Rule (SecurityStep "tells its algorithms") where
  sources := [⟨"33.501", "5.2.3"⟩, ⟨"33.501", "5.3.3"⟩, ⟨"33.501", "5.5.2"⟩]
  strength := .may
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase zucIntegrityMayBeImplementedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "implements 128-NIA3", done := true }
  broken := { roles := ["UE"], deed := "implements 128-NIA3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zucIntegrityMayBeImplemented.watch : Watch zucIntegrityMayBeImplemented where read := onOccasion "tells its algorithms" zucIntegrityMayBeImplementedCases

def ueImplementsLteAlgorithmsCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it supports E-UTRA connected to the 5GC"], deeds := ["implements the ciphering algorithms of 33.401", "implements the integrity algorithms of 33.401"] }]

/-- A UE that supports E-UTRA connected to the 5GC has the ciphering and the integrity algorithms of 33.401. -/
abbrev ueImplementsLteAlgorithms : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.2.2"⟩, ⟨"33.501", "5.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueImplementsLteAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it supports E-UTRA connected to the 5GC", true)], deed := "implements the ciphering algorithms of 33.401", done := true }
  broken := { roles := ["UE"], facts := [("it supports E-UTRA connected to the 5GC", true)], deed := "implements the ciphering algorithms of 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueImplementsLteAlgorithms.watch : Watch ueImplementsLteAlgorithms where read := onOccasion "declares what it supports" ueImplementsLteAlgorithmsCases

def cipheringIsOptionalCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["it is user data between the UE and the gNB"], deeds := ["ciphers it"] },
   { who := ["UE", "gNB"], so := ["it is RRC signalling"], deeds := ["ciphers it"] },
   { who := ["UE", "AMF"], so := ["it is NAS signalling"], deeds := ["ciphers it"] }]

/-- It is an option to cipher user data, RRC signalling and NAS signalling. -/
abbrev cipheringIsOptional : Rule (SecurityStep "sends user data or signalling") where
  sources := [⟨"33.501", "5.2.2"⟩, ⟨"33.501", "5.3.2"⟩, ⟨"33.501", "5.5.1"⟩]
  strength := .may
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase cipheringIsOptionalCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is user data between the UE and the gNB", true)], deed := "ciphers it", done := true }
  broken := { roles := ["UE"], facts := [("it is user data between the UE and the gNB", true)], deed := "ciphers it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cipheringIsOptional.watch : Watch cipheringIsOptional where read := onOccasion "sends user data or signalling" cipheringIsOptionalCases

def cipheringIsUsedWherePermittedCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["it is user data between the UE and the gNB", "the regulations permit ciphering"], deeds := ["ciphers it"] },
   { who := ["UE", "gNB"], so := ["it is RRC signalling", "the regulations permit ciphering"], deeds := ["ciphers it"] },
   { who := ["UE", "AMF"], so := ["it is NAS signalling", "the regulations permit ciphering"], deeds := ["ciphers it"] }]

/-- Ciphering should be used whenever the regulations permit it. -/
abbrev cipheringIsUsedWherePermitted : Rule (SecurityStep "sends user data or signalling") where
  sources := [⟨"33.501", "5.2.2"⟩, ⟨"33.501", "5.3.2"⟩, ⟨"33.501", "5.5.1"⟩]
  strength := .should
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase cipheringIsUsedWherePermittedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is user data between the UE and the gNB", true), ("the regulations permit ciphering", true)], deed := "ciphers it", done := true }
  broken := { roles := ["UE"], facts := [("it is user data between the UE and the gNB", true), ("the regulations permit ciphering", true)], deed := "ciphers it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cipheringIsUsedWherePermitted.watch : Watch cipheringIsUsedWherePermitted where read := onOccasion "sends user data or signalling" cipheringIsUsedWherePermittedCases

def userDataIntegrityIsOptionalCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["it is user data between the UE and the gNB"], deeds := ["protects its integrity"] }]

/-- It is an option to protect the integrity of user data between the UE and the gNB. -/
abbrev userDataIntegrityIsOptional : Rule (SecurityStep "sends user data or signalling") where
  sources := [⟨"33.501", "5.2.3"⟩, ⟨"33.501", "5.3.3"⟩]
  strength := .may
  actors := ["UE", "gNB"]
  applies x := x.inCase userDataIntegrityIsOptionalCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is user data between the UE and the gNB", true)], deed := "protects its integrity", done := true }
  broken := { roles := ["UE"], facts := [("it is user data between the UE and the gNB", true)], deed := "protects its integrity", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userDataIntegrityIsOptional.watch : Watch userDataIntegrityIsOptional where read := onOccasion "sends user data or signalling" userDataIntegrityIsOptionalCases

def userDataHasNoNullIntegrityCases : List SecurityCase :=
  [{ who := ["gNB", "UE"], so := ["it is user data between the UE and the gNB"], deeds := ["protects it with NIA0"] }]

/-- User data between the UE and the gNB is never given the null integrity protection, which would only add octets. -/
abbrev userDataHasNoNullIntegrity : Rule (SecurityStep "sends user data or signalling") where
  sources := [⟨"33.501", "5.3.3"⟩]
  strength := .must
  actors := ["gNB", "UE"]
  applies x := x.inCase userDataHasNoNullIntegrityCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("it is user data between the UE and the gNB", true)], deed := "protects it with NIA0", done := false }
  broken := { roles := ["gNB"], facts := [("it is user data between the UE and the gNB", true)], deed := "protects it with NIA0", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userDataHasNoNullIntegrity.watch : Watch userDataHasNoNullIntegrity where read := onOccasion "sends user data or signalling" userDataHasNoNullIntegrityCases

def nasSignallingHasIntegrityCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is NAS signalling"], no := ["24.501 exempts this message from integrity protection"], deeds := ["protects its integrity"] }]

/-- A NAS message is protected in integrity, except those that 24.501 lists. -/
abbrev nasSignallingHasIntegrity : Rule (SecurityStep "sends user data or signalling") where
  sources := [⟨"33.501", "5.2.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasSignallingHasIntegrityCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is NAS signalling", true), ("24.501 exempts this message from integrity protection", false)], deed := "protects its integrity", done := true }
  broken := { roles := ["UE"], facts := [("it is NAS signalling", true), ("24.501 exempts this message from integrity protection", false)], deed := "protects its integrity", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasSignallingHasIntegrity.watch : Watch nasSignallingHasIntegrity where read := onOccasion "sends user data or signalling" nasSignallingHasIntegrityCases

def rrcSignallingHasRealIntegrityCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["it is RRC signalling"], no := ["38.331 exempts this message from integrity protection", "the session is an emergency session without authentication"], deeds := ["protects its integrity with an algorithm other than NIA0"] }]

/-- An RRC message is protected in integrity with another algorithm than the null one, except those that 38.331 lists and the emergency calls without authentication. -/
abbrev rrcSignallingHasRealIntegrity : Rule (SecurityStep "sends user data or signalling") where
  sources := [⟨"33.501", "5.2.3"⟩, ⟨"33.501", "5.3.3"⟩]
  strength := .must
  actors := ["UE", "gNB"]
  applies x := x.inCase rrcSignallingHasRealIntegrityCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is RRC signalling", true), ("38.331 exempts this message from integrity protection", false), ("the session is an emergency session without authentication", false)], deed := "protects its integrity with an algorithm other than NIA0", done := true }
  broken := { roles := ["UE"], facts := [("it is RRC signalling", true), ("38.331 exempts this message from integrity protection", false), ("the session is an emergency session without authentication", false)], deed := "protects its integrity with an algorithm other than NIA0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcSignallingHasRealIntegrity.watch : Watch rrcSignallingHasRealIntegrity where read := onOccasion "sends user data or signalling" rrcSignallingHasRealIntegrityCases

def amfSignallingHasRealIntegrityCases : List SecurityCase :=
  [{ who := ["AMF", "UE"], so := ["it is NAS signalling"], no := ["24.501 exempts this message from integrity protection", "it belongs to an emergency call"], deeds := ["protects its integrity with an algorithm other than NIA0"] }]

/-- A NAS message is protected in integrity with another algorithm than the null one, except those that 24.501 lists and the emergency calls. This clause exempts all emergency calls, where 5.2.3 speaks of those without authentication. -/
abbrev amfSignallingHasRealIntegrity : Rule (SecurityStep "sends user data or signalling") where
  sources := [⟨"33.501", "5.5.2"⟩]
  strength := .must
  actors := ["AMF", "UE"]
  applies x := x.inCase amfSignallingHasRealIntegrityCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is NAS signalling", true), ("24.501 exempts this message from integrity protection", false), ("it belongs to an emergency call", false)], deed := "protects its integrity with an algorithm other than NIA0", done := true }
  broken := { roles := ["AMF"], facts := [("it is NAS signalling", true), ("24.501 exempts this message from integrity protection", false), ("it belongs to an emergency call", false)], deed := "protects its integrity with an algorithm other than NIA0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSignallingHasRealIntegrity.watch : Watch amfSignallingHasRealIntegrity where read := onOccasion "sends user data or signalling" amfSignallingHasRealIntegrityCases

def nullIntegrityIsForEmergencyOnlyCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["it is RRC signalling"], no := ["the session is an emergency session without authentication"], deeds := ["protects it with NIA0"] },
   { who := ["UE", "AMF"], so := ["it is NAS signalling"], no := ["the session is an emergency session without authentication"], deeds := ["protects it with NIA0"] }]

/-- The null integrity algorithm is allowed for an emergency session without authentication only. -/
abbrev nullIntegrityIsForEmergencyOnly : Rule (SecurityStep "sends user data or signalling") where
  sources := [⟨"33.501", "5.2.3"⟩]
  strength := .must
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase nullIntegrityIsForEmergencyOnlyCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it is RRC signalling", true), ("the session is an emergency session without authentication", false)], deed := "protects it with NIA0", done := false }
  broken := { roles := ["UE"], facts := [("it is RRC signalling", true), ("the session is an emergency session without authentication", false)], deed := "protects it with NIA0", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullIntegrityIsForEmergencyOnly.watch : Watch nullIntegrityIsForEmergencyOnly where read := onOccasion "sends user data or signalling" nullIntegrityIsForEmergencyOnlyCases

def nullIntegrityIsAllowedInEmergencyCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["it is RRC signalling", "the session is an emergency session without authentication"], no := ["it is user data between the UE and the gNB"], deeds := ["protects it with NIA0"] },
   { who := ["UE", "AMF"], so := ["it is NAS signalling", "the session is an emergency session without authentication"], no := ["it is user data between the UE and the gNB"], deeds := ["protects it with NIA0"] }]

/-- In an emergency session without authentication, the null integrity algorithm is allowed for NAS and RRC signalling. -/
abbrev nullIntegrityIsAllowedInEmergency : Rule (SecurityStep "sends user data or signalling") where
  sources := [⟨"33.501", "5.2.3"⟩]
  strength := .may
  actors := ["UE", "gNB", "AMF"]
  applies x := x.inCase nullIntegrityIsAllowedInEmergencyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is RRC signalling", true), ("the session is an emergency session without authentication", true), ("it is user data between the UE and the gNB", false)], deed := "protects it with NIA0", done := true }
  broken := { roles := ["UE"], facts := [("it is RRC signalling", true), ("the session is an emergency session without authentication", true), ("it is user data between the UE and the gNB", false)], deed := "protects it with NIA0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullIntegrityIsAllowedInEmergency.watch : Watch nullIntegrityIsAllowedInEmergency where read := onOccasion "sends user data or signalling" nullIntegrityIsAllowedInEmergencyCases

end FiveG.Security
