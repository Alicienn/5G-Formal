import FiveG.Security.Events

/-! Access to the 5GC over a wireline network, through a W-AGF: for a 5G-RG, which is a UE, for an FN-RG, which has no NAS and lets the W-AGF register it, and for a UE behind one of them (33.501 7B.1 to 7B.5).
What 7B.2 asks in the words of 7.2.1 is in `UntrustedAccess.lean`, and the privacy of a 5G-RG in `DevicesWithoutNas.lean`. A rule for a UE holds for a 5G-RG. The note that a GCI allows the null scheme asks for nothing. -/
namespace FiveG.Security

/-! ## The 5G-RG (33.501 7B.1, 7B.2) -/

def rgSupportsBothMethodsCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["supports 5G AKA", "supports EAP-AKA'"] }]

/-- A 5G-RG supports both 5G AKA and EAP-AKA'. -/
abbrev rgSupportsBothMethods : Rule (SecurityStep "declares what it supports as a residential gateway") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgSupportsBothMethodsCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "supports 5G AKA", done := true }
  broken := { roles := ["5G-RG"], deed := "supports 5G AKA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgSupportsBothMethods.watch : Watch rgSupportsBothMethods where read := onOccasion "declares what it supports as a residential gateway" rgSupportsBothMethodsCases

def rgIsAuthenticatedAtHomeCases : List SecurityCase :=
  [{ who := ["AMF", "AUSF", "5G-RG"], deeds := ["uses the authentication framework of 6.1.3", "has the 5G-RG authenticated by the 3GPP home network"] }]

/-- The authentication is the work of the 3GPP home network, in the framework of 6.1.3, as for any UE. -/
abbrev rgIsAuthenticatedAtHome : Rule (SecurityStep "authenticates a 5G-RG") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF", "AUSF", "5G-RG"]
  applies x := x.inCase rgIsAuthenticatedAtHomeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "uses the authentication framework of 6.1.3", done := true }
  broken := { roles := ["AMF"], deed := "uses the authentication framework of 6.1.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgIsAuthenticatedAtHome.watch : Watch rgIsAuthenticatedAtHome where read := onOccasion "authenticates a 5G-RG" rgIsAuthenticatedAtHomeCases

def rgRegistersByItsProcedureCases : List SecurityCase :=
  [{ who := ["5G-RG"], so := ["it registers via NG-RAN"], deeds := ["follows 23.316 4.11"] },
   { who := ["5G-RG"], so := ["it registers via W-5GAN"], deeds := ["follows 23.316 7.2.1"] }]

/-- The registration procedure is in 23.316, one for NG-RAN and one for the wireline access. -/
abbrev rgRegistersByItsProcedure : Rule (SecurityStep "registers as a 5G-RG") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgRegistersByItsProcedureCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], facts := [("it registers via NG-RAN", true)], deed := "follows 23.316 4.11", done := true }
  broken := { roles := ["5G-RG"], facts := [("it registers via NG-RAN", true)], deed := "follows 23.316 4.11", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgRegistersByItsProcedure.watch : Watch rgRegistersByItsProcedure where read := onOccasion "registers as a 5G-RG" rgRegistersByItsProcedureCases

def rgNasGoesInWcpCases : List SecurityCase :=
  [{ who := ["5G-RG", "W-AGF"], deeds := ["encapsulates the NAS message in a W-CP message"] }]

/-- Between a 5G-RG and the wireline network, NAS messages are in messages of the W-CP stack. -/
abbrev rgNasGoesInWcp : Rule (SecurityStep "sends a NAS message between a 5G-RG and a W-5GAN") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["5G-RG", "W-AGF"]
  applies x := x.inCase rgNasGoesInWcpCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "encapsulates the NAS message in a W-CP message", done := true }
  broken := { roles := ["5G-RG"], deed := "encapsulates the NAS message in a W-CP message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgNasGoesInWcp.watch : Watch rgNasGoesInWcp where read := onOccasion "sends a NAS message between a 5G-RG and a W-5GAN" rgNasGoesInWcpCases

def rgConnectsByWcpFirstCases : List SecurityCase :=
  [{ who := ["5G-RG"], so := ["it registers via W-5GAN"], deeds := ["establishes a W-CP connection with the W-5GAN"] }]

/-- Over this access, a W-CP connection comes first. -/
abbrev rgConnectsByWcpFirst : Rule (SecurityStep "registers as a 5G-RG") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgConnectsByWcpFirstCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], facts := [("it registers via W-5GAN", true)], deed := "establishes a W-CP connection with the W-5GAN", done := true }
  broken := { roles := ["5G-RG"], facts := [("it registers via W-5GAN", true)], deed := "establishes a W-CP connection with the W-5GAN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgConnectsByWcpFirst.watch : Watch rgConnectsByWcpFirst where read := onOccasion "registers as a 5G-RG" rgConnectsByWcpFirstCases

def rgTellsItsCapabilitiesCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["includes the UE security capabilities"] }]

/-- The Registration Request tells the security capabilities. -/
abbrev rgTellsItsCapabilities : Rule (SecurityStep "sends its Registration Request over W-5GAN") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgTellsItsCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "includes the UE security capabilities", done := true }
  broken := { roles := ["5G-RG"], deed := "includes the UE security capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgTellsItsCapabilities.watch : Watch rgTellsItsCapabilities where read := onOccasion "sends its Registration Request over W-5GAN" rgTellsItsCapabilitiesCases

def rgWithoutContextGivesItsSuciCases : List SecurityCase :=
  [{ who := ["5G-RG"], no := ["a security context is available"], deeds := ["includes the SUCI"] }]

/-- A 5G-RG without a security context to use names itself by its SUCI. -/
abbrev rgWithoutContextGivesItsSuci : Rule (SecurityStep "sends its Registration Request over W-5GAN") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgWithoutContextGivesItsSuciCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], facts := [("a security context is available", false)], deed := "includes the SUCI", done := true }
  broken := { roles := ["5G-RG"], facts := [("a security context is available", false)], deed := "includes the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgWithoutContextGivesItsSuci.watch : Watch rgWithoutContextGivesItsSuci where read := onOccasion "sends its Registration Request over W-5GAN" rgWithoutContextGivesItsSuciCases

def rgWithContextGivesItsGutiCases : List SecurityCase :=
  [{ who := ["5G-RG"], so := ["a security context is available"], deeds := ["protects the integrity of the Registration Request", "includes the 5G-GUTI"] }]

/-- With such a context it protects the integrity of the request and gives its 5G-GUTI. -/
abbrev rgWithContextGivesItsGuti : Rule (SecurityStep "sends its Registration Request over W-5GAN") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgWithContextGivesItsGutiCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], facts := [("a security context is available", true)], deed := "protects the integrity of the Registration Request", done := true }
  broken := { roles := ["5G-RG"], facts := [("a security context is available", true)], deed := "protects the integrity of the Registration Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgWithContextGivesItsGuti.watch : Watch rgWithContextGivesItsGuti where read := onOccasion "sends its Registration Request over W-5GAN" rgWithContextGivesItsGutiCases

def rgGutiReplacesTheSuciCases : List SecurityCase :=
  [{ who := ["5G-RG"], so := ["a security context is available"], deeds := ["includes the SUCI"] }]

/-- The SUCI is not given then. -/
abbrev rgGutiReplacesTheSuci : Rule (SecurityStep "sends its Registration Request over W-5GAN") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgGutiReplacesTheSuciCases
  demands x := x.done = false
  respected := { roles := ["5G-RG"], facts := [("a security context is available", true)], deed := "includes the SUCI", done := false }
  broken := { roles := ["5G-RG"], facts := [("a security context is available", true)], deed := "includes the SUCI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgGutiReplacesTheSuci.watch : Watch rgGutiReplacesTheSuci where read := onOccasion "sends its Registration Request over W-5GAN" rgGutiReplacesTheSuciCases

def wagfForwardsTheRequestCases : List SecurityCase :=
  [{ who := ["W-AGF"], deeds := ["selects an AMF as in 23.316", "forwards the Registration Request to the selected AMF in an N2 initial UE message"] }]

/-- The W-AGF selects an AMF as 23.316 says and passes the request on in an N2 initial UE message. -/
abbrev wagfForwardsTheRequest : Rule (SecurityStep "receives the Registration Request of a 5G-RG") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfForwardsTheRequestCases
  demands x := x.done = true
  respected := { roles := ["W-AGF"], deed := "selects an AMF as in 23.316", done := true }
  broken := { roles := ["W-AGF"], deed := "selects an AMF as in 23.316", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfForwardsTheRequest.watch : Watch wagfForwardsTheRequest where read := onOccasion "receives the Registration Request of a 5G-RG" wagfForwardsTheRequestCases

def wagfForwardsTheAcceptCases : List SecurityCase :=
  [{ who := ["W-AGF"], deeds := ["forwards it to the 5G-RG over the established W-CP connection"] }]

/-- The W-AGF passes the Registration Accept to the 5G-RG over the W-CP connection. -/
abbrev wagfForwardsTheAccept : Rule (SecurityStep "receives the NAS Registration Accept for a 5G-RG") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfForwardsTheAcceptCases
  demands x := x.done = true
  respected := { roles := ["W-AGF"], deed := "forwards it to the 5G-RG over the established W-CP connection", done := true }
  broken := { roles := ["W-AGF"], deed := "forwards it to the 5G-RG over the established W-CP connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfForwardsTheAccept.watch : Watch wagfForwardsTheAccept where read := onOccasion "receives the NAS Registration Accept for a 5G-RG" wagfForwardsTheAcceptCases

def laterNasGoesOverWcpCases : List SecurityCase :=
  [{ who := ["5G-RG", "W-AGF"], deeds := ["sends the message over the established W-CP connection"] }]

/-- All later NAS messages between them take the same way. -/
abbrev laterNasGoesOverWcp : Rule (SecurityStep "sends a NAS message between a 5G-RG and its W-AGF after the Registration Accept") where
  sources := [⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["5G-RG", "W-AGF"]
  applies x := x.inCase laterNasGoesOverWcpCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "sends the message over the established W-CP connection", done := true }
  broken := { roles := ["5G-RG"], deed := "sends the message over the established W-CP connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterNasGoesOverWcp.watch : Watch laterNasGoesOverWcp where read := onOccasion "sends a NAS message between a 5G-RG and its W-AGF after the Registration Accept" laterNasGoesOverWcpCases

def rgCarriesNasForItsDevicesCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["acts as the end point of N1 for the AUN3 devices", "provides the NAS signalling connection for the AUN3 devices"] }]

/-- The 5G-RG is the end of N1 for the AUN3 devices behind it, and has the NAS signalling connection for them. -/
abbrev rgCarriesNasForItsDevices : Rule (SecurityStep "serves AUN3 devices") where
  sources := [⟨"33.501", "7B.1"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgCarriesNasForItsDevicesCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "acts as the end point of N1 for the AUN3 devices", done := true }
  broken := { roles := ["5G-RG"], deed := "acts as the end point of N1 for the AUN3 devices", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgCarriesNasForItsDevices.watch : Watch rgCarriesNasForItsDevices where read := onOccasion "serves AUN3 devices" rgCarriesNasForItsDevicesCases

/-! ## The FN-RG: request (33.501 7B.1, 7B.3) -/

def wagfSpeaksNasForTheFnRgCases : List SecurityCase :=
  [{ who := ["W-AGF"], deeds := ["performs the registration procedure on behalf of the FN-RG", "acts as the end point of N1 for the FN-RG", "provides the NAS signalling connection for the FN-RG"] }]

/-- The W-AGF registers the FN-RG in its name, and is the end of N1 with the NAS signalling connection for it. -/
abbrev wagfSpeaksNasForTheFnRg : Rule (SecurityStep "serves an FN-RG") where
  sources := [⟨"33.501", "7B.1"⟩, ⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfSpeaksNasForTheFnRgCases
  demands x := x.done = true
  respected := { roles := ["W-AGF"], deed := "performs the registration procedure on behalf of the FN-RG", done := true }
  broken := { roles := ["W-AGF"], deed := "performs the registration procedure on behalf of the FN-RG", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfSpeaksNasForTheFnRg.watch : Watch wagfSpeaksNasForTheFnRg where read := onOccasion "serves an FN-RG" wagfSpeaksNasForTheFnRgCases

def fnRgConnectsToTheWagfCases : List SecurityCase :=
  [{ who := ["FN-RG", "W-AGF"], deeds := ["establishes a layer-2 connection between the FN-RG and the FAGF function"] }]

/-- A connection of layer 2 links the FN-RG and the FAGF function of the W-AGF. -/
abbrev fnRgConnectsToTheWagf : Rule (SecurityStep "connects an FN-RG to the W-AGF") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["FN-RG", "W-AGF"]
  applies x := x.inCase fnRgConnectsToTheWagfCases
  demands x := x.done = true
  respected := { roles := ["FN-RG"], deed := "establishes a layer-2 connection between the FN-RG and the FAGF function", done := true }
  broken := { roles := ["FN-RG"], deed := "establishes a layer-2 connection between the FN-RG and the FAGF function", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fnRgConnectsToTheWagf.watch : Watch fnRgConnectsToTheWagf where read := onOccasion "connects an FN-RG to the W-AGF" fnRgConnectsToTheWagfCases

def wagfMayAuthenticateTheFnRgCases : List SecurityCase :=
  [{ who := ["W-AGF"], deeds := ["authenticates the FN-RG"] }]

/-- The W-AGF may authenticate the FN-RG, as the local policy has it and by a method from outside 3GPP. -/
abbrev wagfMayAuthenticateTheFnRg : Rule (SecurityStep "connects an FN-RG to the W-AGF") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .may
  actors := ["W-AGF"]
  applies x := x.inCase wagfMayAuthenticateTheFnRgCases
  demands x := x.done = true
  respected := { roles := ["W-AGF"], deed := "authenticates the FN-RG", done := true }
  broken := { roles := ["W-AGF"], deed := "authenticates the FN-RG", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfMayAuthenticateTheFnRg.watch : Watch wagfMayAuthenticateTheFnRg where read := onOccasion "connects an FN-RG to the W-AGF" wagfMayAuthenticateTheFnRgCases

def amfTrustRestsOnN2Cases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the W-5GAN and the AMF authenticated each other by NDS/IP or DTLS"], deeds := ["trusts the W-5GAN"] }]

/-- The AMF trusts the wireline network because both authenticated each other when the security of N2 was set up, by NDS/IP or DTLS. -/
abbrev amfTrustRestsOnN2 : Rule (SecurityStep "receives over N2 a request in the name of an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfTrustRestsOnN2Cases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the W-5GAN and the AMF authenticated each other by NDS/IP or DTLS", true)], deed := "trusts the W-5GAN", done := true }
  broken := { roles := ["AMF"], facts := [("the W-5GAN and the AMF authenticated each other by NDS/IP or DTLS", true)], deed := "trusts the W-5GAN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfTrustRestsOnN2.watch : Watch amfTrustRestsOnN2 where read := onOccasion "receives over N2 a request in the name of an FN-RG" amfTrustRestsOnN2Cases

def noTrustWithoutItCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the W-5GAN and the AMF authenticated each other by NDS/IP or DTLS"], deeds := ["trusts the W-5GAN"] }]

/-- Without this authentication there is no such trust. -/
abbrev noTrustWithoutIt : Rule (SecurityStep "receives over N2 a request in the name of an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noTrustWithoutItCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the W-5GAN and the AMF authenticated each other by NDS/IP or DTLS", false)], deed := "trusts the W-5GAN", done := false }
  broken := { roles := ["AMF"], facts := [("the W-5GAN and the AMF authenticated each other by NDS/IP or DTLS", false)], deed := "trusts the W-5GAN", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTrustWithoutIt.watch : Watch noTrustWithoutIt where read := onOccasion "receives over N2 a request in the name of an FN-RG" noTrustWithoutItCases

def wagfRegistersTheFnRgCases : List SecurityCase :=
  [{ who := ["W-AGF"], deeds := ["generates a Registration Request", "includes the SUCI of the FN-RG", "sends the Registration Request to the AMF over N2"] }]

/-- The W-AGF writes a Registration Request with the SUCI of the FN-RG and sends it to the AMF over N2. -/
abbrev wagfRegistersTheFnRg : Rule (SecurityStep "registers an FN-RG in its name") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfRegistersTheFnRgCases
  demands x := x.done = true
  respected := { roles := ["W-AGF"], deed := "generates a Registration Request", done := true }
  broken := { roles := ["W-AGF"], deed := "generates a Registration Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfRegistersTheFnRg.watch : Watch wagfRegistersTheFnRg where read := onOccasion "registers an FN-RG in its name" wagfRegistersTheFnRgCases

def fnRgSuciUsesTheNullSchemeCases : List SecurityCase :=
  [{ who := ["W-AGF"], deeds := ["constructs the SUCI with the null scheme"] }]

/-- The W-AGF constructs this SUCI with the null scheme, as 23.316 says. -/
abbrev fnRgSuciUsesTheNullScheme : Rule (SecurityStep "registers an FN-RG in its name") where
  sources := [⟨"33.501", "7B.5"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase fnRgSuciUsesTheNullSchemeCases
  demands x := x.done = true
  respected := { roles := ["W-AGF"], deed := "constructs the SUCI with the null scheme", done := true }
  broken := { roles := ["W-AGF"], deed := "constructs the SUCI with the null scheme", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fnRgSuciUsesTheNullScheme.watch : Watch fnRgSuciUsesTheNullScheme where read := onOccasion "registers an FN-RG in its name" fnRgSuciUsesTheNullSchemeCases

def wagfTellsThatItAuthenticatedCases : List SecurityCase :=
  [{ who := ["W-AGF"], so := ["it authenticated the FN-RG"], deeds := ["indicates in the N2 message that it authenticated the FN-RG"] }]

/-- The N2 message tells that the W-AGF authenticated the FN-RG. -/
abbrev wagfTellsThatItAuthenticated : Rule (SecurityStep "registers an FN-RG in its name") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfTellsThatItAuthenticatedCases
  demands x := x.done = true
  respected := { roles := ["W-AGF"], facts := [("it authenticated the FN-RG", true)], deed := "indicates in the N2 message that it authenticated the FN-RG", done := true }
  broken := { roles := ["W-AGF"], facts := [("it authenticated the FN-RG", true)], deed := "indicates in the N2 message that it authenticated the FN-RG", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfTellsThatItAuthenticated.watch : Watch wagfTellsThatItAuthenticated where read := onOccasion "registers an FN-RG in its name" wagfTellsThatItAuthenticatedCases

def wagfTellsNoFalseAuthenticationCases : List SecurityCase :=
  [{ who := ["W-AGF"], no := ["it authenticated the FN-RG"], deeds := ["indicates in the N2 message that it authenticated the FN-RG"] }]

/-- It does not tell so of an FN-RG that it did not authenticate. -/
abbrev wagfTellsNoFalseAuthentication : Rule (SecurityStep "registers an FN-RG in its name") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfTellsNoFalseAuthenticationCases
  demands x := x.done = false
  respected := { roles := ["W-AGF"], facts := [("it authenticated the FN-RG", false)], deed := "indicates in the N2 message that it authenticated the FN-RG", done := false }
  broken := { roles := ["W-AGF"], facts := [("it authenticated the FN-RG", false)], deed := "indicates in the N2 message that it authenticated the FN-RG", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfTellsNoFalseAuthentication.watch : Watch wagfTellsNoFalseAuthentication where read := onOccasion "registers an FN-RG in its name" wagfTellsNoFalseAuthenticationCases

/-! ## The FN-RG: the home network (33.501 7B.3, steps 5 to 13) -/

def amfPassesTheFnRgOnCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["selects an AUSF based on the received SUCI", "sends a Nausf_UEAuthentication_Authenticate Request", "includes the SUCI of the FN-RG", "includes the authenticated indication of the W-AGF"] }]

/-- The AMF selects an AUSF by the SUCI and sends it an authentication request with the SUCI and with what the W-AGF indicated. -/
abbrev amfPassesTheFnRgOn : Rule (SecurityStep "receives the registration of an FN-RG from the W-AGF") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfPassesTheFnRgOnCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "selects an AUSF based on the received SUCI", done := true }
  broken := { roles := ["AMF"], deed := "selects an AUSF based on the received SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfPassesTheFnRgOn.watch : Watch amfPassesTheFnRgOn where read := onOccasion "receives the registration of an FN-RG from the W-AGF" amfPassesTheFnRgOnCases

def ausfPassesTheFnRgOnCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["sends a Nudm_UEAuthentication_Get Request", "includes the SUCI of the FN-RG", "includes the authenticated indication"] }]

/-- The AUSF asks the UDM with the same two things. -/
abbrev ausfPassesTheFnRgOn : Rule (SecurityStep "receives the authentication request for an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfPassesTheFnRgOnCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "sends a Nudm_UEAuthentication_Get Request", done := true }
  broken := { roles := ["AUSF"], deed := "sends a Nudm_UEAuthentication_Get Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfPassesTheFnRgOn.watch : Watch ausfPassesTheFnRgOn where read := onOccasion "receives the authentication request for an FN-RG" ausfPassesTheFnRgOnCases

def udmResolvesTheFnRgCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["invokes the SIDF to map the SUCI to the SUPI", "sends a Nudm_UEAuthentication_Get Response", "includes the SUPI of the FN-RG"] }]

/-- The UDM has the SIDF map the SUCI to the SUPI, and answers the AUSF with this SUPI. -/
abbrev udmResolvesTheFnRg : Rule (SecurityStep "receives the request for authentication data of an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmResolvesTheFnRgCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "invokes the SIDF to map the SUCI to the SUPI", done := true }
  broken := { roles := ["UDM"], deed := "invokes the SIDF to map the SUCI to the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmResolvesTheFnRg.watch : Watch udmResolvesTheFnRg where read := onOccasion "receives the request for authentication data of an FN-RG" udmResolvesTheFnRgCases

def udmWaivesTheAuthenticationCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the subscription profile allows it", "the W-5GAN indicated a completed authentication"], deeds := ["decides that authentication by the home network is not required", "includes the indication that authentication by the home network is not required"] }]

/-- If the subscription allows it and the wireline network says that it authenticated the FN-RG, the UDM decides that the home network need not do so, and tells it in its answer. -/
abbrev udmWaivesTheAuthentication : Rule (SecurityStep "receives the request for authentication data of an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmWaivesTheAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the subscription profile allows it", true), ("the W-5GAN indicated a completed authentication", true)], deed := "decides that authentication by the home network is not required", done := true }
  broken := { roles := ["UDM"], facts := [("the subscription profile allows it", true), ("the W-5GAN indicated a completed authentication", true)], deed := "decides that authentication by the home network is not required", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmWaivesTheAuthentication.watch : Watch udmWaivesTheAuthentication where read := onOccasion "receives the request for authentication data of an FN-RG" udmWaivesTheAuthenticationCases

def udmWaivesNothingWithoutReasonCases : List SecurityCase :=
  [{ who := ["UDM"], no := ["the subscription profile allows it"], deeds := ["decides that authentication by the home network is not required"] },
   { who := ["UDM"], no := ["the W-5GAN indicated a completed authentication"], deeds := ["decides that authentication by the home network is not required"] }]

/-- If one of the two is missing, the decision has no base. -/
abbrev udmWaivesNothingWithoutReason : Rule (SecurityStep "receives the request for authentication data of an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmWaivesNothingWithoutReasonCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the subscription profile allows it", false)], deed := "decides that authentication by the home network is not required", done := false }
  broken := { roles := ["UDM"], facts := [("the subscription profile allows it", false)], deed := "decides that authentication by the home network is not required", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmWaivesNothingWithoutReason.watch : Watch udmWaivesNothingWithoutReason where read := onOccasion "receives the request for authentication data of an FN-RG" udmWaivesNothingWithoutReasonCases

def ausfChecksTheWaiverCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["checks the indication set by the UDM"] },
   { who := ["AUSF"], so := ["the UDM indicated that authentication is not required"], deeds := ["sends a Nausf_UEAuthentication_Authenticate Response", "includes the SUPI of the FN-RG", "includes the indication that authentication by the home network is not required"] }]

/-- The AUSF checks the indication of the UDM, and answers the AMF with the SUPI and this indication. -/
abbrev ausfChecksTheWaiver : Rule (SecurityStep "receives the answer of the UDM for an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfChecksTheWaiverCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "checks the indication set by the UDM", done := true }
  broken := { roles := ["AUSF"], deed := "checks the indication set by the UDM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfChecksTheWaiver.watch : Watch ausfChecksTheWaiver where read := onOccasion "receives the answer of the UDM for an FN-RG" ausfChecksTheWaiverCases

def ausfDoesNotAuthenticateTheFnRgCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the UDM indicated that authentication is not required"], deeds := ["performs authentication", "includes KSEAF"] }]

/-- It runs no authentication, and there is no KSEAF in the answer. -/
abbrev ausfDoesNotAuthenticateTheFnRg : Rule (SecurityStep "receives the answer of the UDM for an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfDoesNotAuthenticateTheFnRgCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the UDM indicated that authentication is not required", true)], deed := "performs authentication", done := false }
  broken := { roles := ["AUSF"], facts := [("the UDM indicated that authentication is not required", true)], deed := "performs authentication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfDoesNotAuthenticateTheFnRg.watch : Watch ausfDoesNotAuthenticateTheFnRg where read := onOccasion "receives the answer of the UDM for an FN-RG" ausfDoesNotAuthenticateTheFnRgCases

def amfUsesNullSecurityForTheFnRgCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["checks the indication that authentication is not required"] },
   { who := ["AMF"], so := ["the answer indicates that authentication is not required"], deeds := ["establishes NAS security with the W-AGF with NULL encryption and NULL integrity protection"] }]

/-- After a look at the indication, the AMF sets up NAS security with the W-AGF, with null ciphering and null integrity. -/
abbrev amfUsesNullSecurityForTheFnRg : Rule (SecurityStep "receives the answer of the AUSF for an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfUsesNullSecurityForTheFnRgCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "checks the indication that authentication is not required", done := true }
  broken := { roles := ["AMF"], deed := "checks the indication that authentication is not required", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfUsesNullSecurityForTheFnRg.watch : Watch amfUsesNullSecurityForTheFnRg where read := onOccasion "receives the answer of the AUSF for an FN-RG" amfUsesNullSecurityForTheFnRgCases

def amfAcceptsTheFnRgCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends a Registration Accept to the W-AGF", "includes the 5G-GUTI"] }]

/-- The AMF sends the W-AGF the Registration Accept, with the 5G-GUTI. -/
abbrev amfAcceptsTheFnRg : Rule (SecurityStep "has NAS security with the W-AGF for an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfAcceptsTheFnRgCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends a Registration Accept to the W-AGF", done := true }
  broken := { roles := ["AMF"], deed := "sends a Registration Accept to the W-AGF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAcceptsTheFnRg.watch : Watch amfAcceptsTheFnRg where read := onOccasion "has NAS security with the W-AGF for an FN-RG" amfAcceptsTheFnRgCases

def wagfKeepsTheGutiCases : List SecurityCase :=
  [{ who := ["W-AGF"], deeds := ["sends a Registration Complete to the AMF", "stores the 5G-GUTI"] }]

/-- The W-AGF answers with the Registration Complete, and stores the 5G-GUTI for the NAS procedures to come. -/
abbrev wagfKeepsTheGuti : Rule (SecurityStep "receives the Registration Accept for an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfKeepsTheGutiCases
  demands x := x.done = true
  respected := { roles := ["W-AGF"], deed := "sends a Registration Complete to the AMF", done := true }
  broken := { roles := ["W-AGF"], deed := "sends a Registration Complete to the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfKeepsTheGuti.watch : Watch wagfKeepsTheGuti where read := onOccasion "receives the Registration Accept for an FN-RG" wagfKeepsTheGutiCases

/-! ## A UE behind a residential gateway (33.501 7B.1, 7B.4) -/

def ueBehindAGatewaySupportsAnAccessCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["supports untrusted or trusted non-3GPP access"] }]

/-- Such a UE supports untrusted access, trusted access, or both. -/
abbrev ueBehindAGatewaySupportsAnAccess : Rule (SecurityStep "declares what it supports to reach the 5GC from behind a residential gateway") where
  sources := [⟨"33.501", "7B.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueBehindAGatewaySupportsAnAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "supports untrusted or trusted non-3GPP access", done := true }
  broken := { roles := ["UE"], deed := "supports untrusted or trusted non-3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueBehindAGatewaySupportsAnAccess.watch : Watch ueBehindAGatewaySupportsAnAccess where read := onOccasion "declares what it supports to reach the 5GC from behind a residential gateway" ueBehindAGatewaySupportsAnAccessCases

def ueBehindAGatewayMayUseItCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is behind an FN-RG"], deeds := ["uses untrusted non-3GPP access as in 23.502 4.12.2.2"] },
   { who := ["UE"], so := ["it is behind a 5G-RG"], deeds := ["uses untrusted non-3GPP access as in 23.502 4.12.2.2", "uses trusted non-3GPP access as in 23.502 4.12a.2.2"] }]

/-- From behind an FN-RG a UE can take untrusted access through an N3IWF; from behind a 5G-RG, that or trusted access through a TNGF. -/
abbrev ueBehindAGatewayMayUseIt : Rule (SecurityStep "accesses the 5GC from behind a residential gateway") where
  sources := [⟨"33.501", "7B.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueBehindAGatewayMayUseItCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is behind an FN-RG", true)], deed := "uses untrusted non-3GPP access as in 23.502 4.12.2.2", done := true }
  broken := { roles := ["UE"], facts := [("it is behind an FN-RG", true)], deed := "uses untrusted non-3GPP access as in 23.502 4.12.2.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueBehindAGatewayMayUseIt.watch : Watch ueBehindAGatewayMayUseIt where read := onOccasion "accesses the 5GC from behind a residential gateway" ueBehindAGatewayMayUseItCases

def nswoMayBeUsedBehindAGatewayCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it connects to the residential gateway via WLAN that supports IEEE 802.1X"], deeds := ["uses the NSWO authentication procedure of annex S"] }]

/-- Over a WLAN with IEEE 802.1X, it can use the NSWO authentication of annex S. -/
abbrev nswoMayBeUsedBehindAGateway : Rule (SecurityStep "accesses the 5GC from behind a residential gateway") where
  sources := [⟨"33.501", "7B.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase nswoMayBeUsedBehindAGatewayCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it connects to the residential gateway via WLAN that supports IEEE 802.1X", true)], deed := "uses the NSWO authentication procedure of annex S", done := true }
  broken := { roles := ["UE"], facts := [("it connects to the residential gateway via WLAN that supports IEEE 802.1X", true)], deed := "uses the NSWO authentication procedure of annex S", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nswoMayBeUsedBehindAGateway.watch : Watch nswoMayBeUsedBehindAGateway where read := onOccasion "accesses the 5GC from behind a residential gateway" nswoMayBeUsedBehindAGatewayCases

def authenticationIsThatOfTheAccessCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it uses untrusted non-3GPP access"], deeds := ["is authenticated as in 7.2.1"] },
   { who := ["UE"], so := ["it uses trusted non-3GPP access"], deeds := ["is authenticated as in 7A.2.1"] }]

/-- Its authentication is the one of the access that it takes. -/
abbrev authenticationIsThatOfTheAccess : Rule (SecurityStep "is authenticated from behind a residential gateway") where
  sources := [⟨"33.501", "7B.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase authenticationIsThatOfTheAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it uses untrusted non-3GPP access", true)], deed := "is authenticated as in 7.2.1", done := true }
  broken := { roles := ["UE"], facts := [("it uses untrusted non-3GPP access", true)], deed := "is authenticated as in 7.2.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationIsThatOfTheAccess.watch : Watch authenticationIsThatOfTheAccess where read := onOccasion "is authenticated from behind a residential gateway" authenticationIsThatOfTheAccessCases

end FiveG.Security
