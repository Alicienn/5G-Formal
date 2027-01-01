import FiveG.Security.Events

/-! The use of EAP methods other than EAP-AKA' for the primary authentication in private networks, with EAP-TLS as example (33.501 annex B).
The annex is informative: nobody has to use such a method. The rules hold for a node that does, and each occasion says so. The steps are those of an example; TLS resumption, or the privacy option of TLS 1.2, would change some. Notes ask for nothing. Whether the operator gives privacy in TLS, in NAS or in both is its choice. -/
namespace FiveG.Security

/-! ## Every additional method (33.501 B.1, B.3) -/

def privateNetworksUseNaisCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["uses the NAI format for the SUPI and the SUCI"] }]

/-- In a private network the SUPI and the SUCI are better in the form of a NAI. -/
abbrev privateNetworksUseNais : Rule (SecurityStep "encodes a SUPI or SUCI in a private network") where
  sources := [⟨"33.501", "B.1"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase privateNetworksUseNaisCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the NAI format for the SUPI and the SUCI", done := true }
  broken := { roles := ["UE"], deed := "uses the NAI format for the SUPI and the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def privateNetworksUseNais.watch : Watch privateNetworksUseNais where read := onOccasion "encodes a SUPI or SUCI in a private network" privateNetworksUseNaisCases

def realmIsAlwaysThereCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the NAI format is used"], deeds := ["includes the realm part in the NAI"] }]

/-- The realm is always in the NAI: it leads to the UDM. -/
abbrev realmIsAlwaysThere : Rule (SecurityStep "encodes a SUPI or SUCI in a private network") where
  sources := [⟨"33.501", "B.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase realmIsAlwaysThereCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the NAI format is used", true)], deed := "includes the realm part in the NAI", done := true }
  broken := { roles := ["UE"], facts := [("the NAI format is used", true)], deed := "includes the realm part in the NAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def realmIsAlwaysThere.watch : Watch realmIsAlwaysThere where read := onOccasion "encodes a SUPI or SUCI in a private network" realmIsAlwaysThereCases

def additionalMethodBindsTheNetworkCases : List SecurityCase :=
  [{ who := ["UE", "AUSF"], deeds := ["binds the serving network name to the anchor key"] }]

/-- The derivation of the anchor key takes the serving network name. -/
abbrev additionalMethodBindsTheNetwork : Rule (SecurityStep "derives the anchor key after an EAP method of annex B") where
  sources := [⟨"33.501", "B.3"⟩]
  strength := .must
  actors := ["UE", "AUSF"]
  applies x := x.inCase additionalMethodBindsTheNetworkCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "binds the serving network name to the anchor key", done := true }
  broken := { roles := ["UE"], deed := "binds the serving network name to the anchor key", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalMethodBindsTheNetwork.watch : Watch additionalMethodBindsTheNetwork where read := onOccasion "derives the anchor key after an EAP method of annex B" additionalMethodBindsTheNetworkCases

def emskGivesKausfCases : List SecurityCase :=
  [{ who := ["UE", "AUSF"], deeds := ["uses the most significant 256 bits of EMSK as KAUSF", "calculates KSEAF from KAUSF as in A.6"] }]

/-- KAUSF is the first 256 bits of the EMSK, and KSEAF comes from it as annex A.6 says. -/
abbrev emskGivesKausf : Rule (SecurityStep "derives the anchor key after an EAP method of annex B") where
  sources := [⟨"33.501", "B.2.1.1"⟩, ⟨"33.501", "B.3"⟩]
  strength := .must
  actors := ["UE", "AUSF"]
  applies x := x.inCase emskGivesKausfCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the most significant 256 bits of EMSK as KAUSF", done := true }
  broken := { roles := ["UE"], deed := "uses the most significant 256 bits of EMSK as KAUSF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emskGivesKausf.watch : Watch emskGivesKausf where read := onOccasion "derives the anchor key after an EAP method of annex B" emskGivesKausfCases

def seafNamesTheNetworkCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["includes the serving network name constructed as in 6.1.1.4"] }]

/-- The SEAF gives the serving network name, constructed as 6.1.1.4 says, in its first request. -/
abbrev seafNamesTheNetwork : Rule (SecurityStep "starts at the AUSF an authentication with an EAP method of annex B") where
  sources := [⟨"33.501", "B.3"⟩]
  strength := .must
  actors := ["SEAF"]
  applies x := x.inCase seafNamesTheNetworkCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "includes the serving network name constructed as in 6.1.1.4", done := true }
  broken := { roles := ["SEAF"], deed := "includes the serving network name constructed as in 6.1.1.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafNamesTheNetwork.watch : Watch seafNamesTheNetwork where read := onOccasion "starts at the AUSF an authentication with an EAP method of annex B" seafNamesTheNetworkCases

def ausfChecksTheNetworkCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["verifies that the SEAF is authorized to use the serving network name"] }]

/-- The AUSF verifies before that the SEAF is entitled to this name. -/
abbrev ausfChecksTheNetwork : Rule (SecurityStep "is about to calculate KSEAF with the serving network name of a SEAF, after an EAP method of annex B") where
  sources := [⟨"33.501", "B.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfChecksTheNetworkCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "verifies that the SEAF is authorized to use the serving network name", done := true }
  broken := { roles := ["AUSF"], deed := "verifies that the SEAF is authorized to use the serving network name", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfChecksTheNetwork.watch : Watch ausfChecksTheNetwork where read := onOccasion "is about to calculate KSEAF with the serving network name of a SEAF, after an EAP method of annex B" ausfChecksTheNetworkCases

def unentitledNetworkGetsNoKeyCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the SEAF is authorized to use the serving network name"], deeds := ["calculates KSEAF with the serving network name"] }]

/-- Without this right, the name is not used. -/
abbrev unentitledNetworkGetsNoKey : Rule (SecurityStep "is about to calculate KSEAF with the serving network name of a SEAF, after an EAP method of annex B") where
  sources := [⟨"33.501", "B.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase unentitledNetworkGetsNoKeyCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the SEAF is authorized to use the serving network name", false)], deed := "calculates KSEAF with the serving network name", done := false }
  broken := { roles := ["AUSF"], facts := [("the SEAF is authorized to use the serving network name", false)], deed := "calculates KSEAF with the serving network name", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unentitledNetworkGetsNoKey.watch : Watch unentitledNetworkGetsNoKey where read := onOccasion "is about to calculate KSEAF with the serving network name of a SEAF, after an EAP method of annex B" unentitledNetworkGetsNoKeyCases

/-! ## Parameters of every request (33.501 B.2.1.1) -/

def requestHasItsParametersCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["includes the ngKSI", "includes the ABBA parameter", "sets the ABBA parameter as in A.7.1"] }]

/-- Each message that carries EAP to the UE has the ngKSI and the ABBA parameter, the latter as annex A.7.1 says. -/
abbrev requestHasItsParameters : Rule (SecurityStep "sends the UE a message of an EAP authentication by a method of annex B") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["SEAF"]
  applies x := x.inCase requestHasItsParametersCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "includes the ngKSI", done := true }
  broken := { roles := ["SEAF"], deed := "includes the ngKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHasItsParameters.watch : Watch requestHasItsParameters where read := onOccasion "sends the UE a message of an EAP authentication by a method of annex B" requestHasItsParametersCases

def parametersStayTheSameCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["it sent the ngKSI and the ABBA parameter before in this authentication"], deeds := ["changes the value of the ngKSI", "changes the value of the ABBA parameter"] }]

/-- Their values stay those of the beginning as long as the authentication lasts. -/
abbrev parametersStayTheSame : Rule (SecurityStep "sends the UE a message of an EAP authentication by a method of annex B") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["SEAF"]
  applies x := x.inCase parametersStayTheSameCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("it sent the ngKSI and the ABBA parameter before in this authentication", true)], deed := "changes the value of the ngKSI", done := false }
  broken := { roles := ["SEAF"], facts := [("it sent the ngKSI and the ABBA parameter before in this authentication", true)], deed := "changes the value of the ngKSI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersStayTheSame.watch : Watch parametersStayTheSame where read := onOccasion "sends the UE a message of an EAP authentication by a method of annex B" parametersStayTheSameCases

/-! ## EAP-TLS: start (33.501 B.2.1.1, steps 1 to 7) -/

def ueRegistersForEapTlsCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["includes the SUCI in the Registration Request"] }]

/-- The UE gives its SUCI in the Registration Request. -/
abbrev ueRegistersForEapTls : Rule (SecurityStep "registers with a network that authenticates by EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueRegistersForEapTlsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "includes the SUCI in the Registration Request", done := true }
  broken := { roles := ["UE"], deed := "includes the SUCI in the Registration Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRegistersForEapTls.watch : Watch ueRegistersForEapTls where read := onOccasion "registers with a network that authenticates by EAP-TLS" ueRegistersForEapTlsCases

def onlyTheUsernameIsEncryptedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the SUPI is in NAI format"], deeds := ["encrypts the username part with the selected protection scheme", "includes the realm part"] }]

/-- Of a SUPI in the NAI format, the scheme encrypts the username, and the realm is there for the routing. -/
abbrev onlyTheUsernameIsEncrypted : Rule (SecurityStep "registers with a network that authenticates by EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onlyTheUsernameIsEncryptedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the SUPI is in NAI format", true)], deed := "encrypts the username part with the selected protection scheme", done := true }
  broken := { roles := ["UE"], facts := [("the SUPI is in NAI format", true)], deed := "encrypts the username part with the selected protection scheme", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheUsernameIsEncrypted.watch : Watch onlyTheUsernameIsEncrypted where read := onOccasion "registers with a network that authenticates by EAP-TLS" onlyTheUsernameIsEncryptedCases

def realmIsNotEncryptedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the SUPI is in NAI format"], deeds := ["encrypts the realm part"] }]

/-- The realm itself is not encrypted. -/
abbrev realmIsNotEncrypted : Rule (SecurityStep "registers with a network that authenticates by EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase realmIsNotEncryptedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the SUPI is in NAI format", true)], deed := "encrypts the realm part", done := false }
  broken := { roles := ["UE"], facts := [("the SUPI is in NAI format", true)], deed := "encrypts the realm part", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def realmIsNotEncrypted.watch : Watch realmIsNotEncrypted where read := onOccasion "registers with a network that authenticates by EAP-TLS" realmIsNotEncryptedCases

def seafStartsEapTlsCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["sends a Nausf_UEAuthentication_Authenticate Request", "includes the SUCI and the serving network name"] }]

/-- The SEAF sends the AUSF a request with the SUCI and the serving network name. -/
abbrev seafStartsEapTls : Rule (SecurityStep "receives the Registration Request of a UE in a network that authenticates by EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["SEAF"]
  applies x := x.inCase seafStartsEapTlsCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "sends a Nausf_UEAuthentication_Authenticate Request", done := true }
  broken := { roles := ["SEAF"], deed := "sends a Nausf_UEAuthentication_Authenticate Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafStartsEapTls.watch : Watch seafStartsEapTls where read := onOccasion "receives the Registration Request of a UE in a network that authenticates by EAP-TLS" seafStartsEapTlsCases

def ausfAsksTheUdmForEapTlsCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["sends a Nudm_UEAuthentication_Get Request", "includes the SUCI and the serving network name"] }]

/-- The AUSF sends the UDM a request with the same two. -/
abbrev ausfAsksTheUdmForEapTls : Rule (SecurityStep "receives the first authentication request in a network that authenticates by EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfAsksTheUdmForEapTlsCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "sends a Nudm_UEAuthentication_Get Request", done := true }
  broken := { roles := ["AUSF"], deed := "sends a Nudm_UEAuthentication_Get Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfAsksTheUdmForEapTls.watch : Watch ausfAsksTheUdmForEapTls where read := onOccasion "receives the first authentication request in a network that authenticates by EAP-TLS" ausfAsksTheUdmForEapTlsCases

def udmSelectsAfterTheSupiCases : List SecurityCase :=
  [{ who := ["SIDF"], so := ["a SUCI is received"], deeds := ["de-conceals the SUCI to the SUPI"] },
   { who := ["UDM"], deeds := ["selects the primary authentication method"] }]

/-- A SUCI is turned into the SUPI by the SIDF; then the UDM selects the method. -/
abbrev udmSelectsAfterTheSupi : Rule (SecurityStep "receives the request for authentication data in a network that authenticates by EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["SIDF", "UDM"]
  applies x := x.inCase udmSelectsAfterTheSupiCases
  demands x := x.done = true
  respected := { roles := ["SIDF"], facts := [("a SUCI is received", true)], deed := "de-conceals the SUCI to the SUPI", done := true }
  broken := { roles := ["SIDF"], facts := [("a SUCI is received", true)], deed := "de-conceals the SUCI to the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmSelectsAfterTheSupi.watch : Watch udmSelectsAfterTheSupi where read := onOccasion "receives the request for authentication data in a network that authenticates by EAP-TLS" udmSelectsAfterTheSupiCases

def udmIndicatesEapTlsCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["it chose EAP-TLS"], deeds := ["sends the SUPI and an indicator to choose EAP-TLS in the Nudm_UEAuthentication_Get Response"] }]

/-- If it is EAP-TLS, the answer has the SUPI and an indicator for it. -/
abbrev udmIndicatesEapTls : Rule (SecurityStep "has selected the primary authentication method in a network that authenticates by EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmIndicatesEapTlsCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("it chose EAP-TLS", true)], deed := "sends the SUPI and an indicator to choose EAP-TLS in the Nudm_UEAuthentication_Get Response", done := true }
  broken := { roles := ["UDM"], facts := [("it chose EAP-TLS", true)], deed := "sends the SUPI and an indicator to choose EAP-TLS in the Nudm_UEAuthentication_Get Response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmIndicatesEapTls.watch : Watch udmIndicatesEapTls where read := onOccasion "has selected the primary authentication method in a network that authenticates by EAP-TLS" udmIndicatesEapTlsCases

def ausfStartsEapTlsCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["chooses EAP-TLS", "sends the EAP-Request/EAP-TLS with TLS start to the SEAF"] }]

/-- The AUSF takes EAP-TLS and sends the SEAF the TLS start. -/
abbrev ausfStartsEapTls : Rule (SecurityStep "receives from the UDM the SUPI and the indicator for EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfStartsEapTlsCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "chooses EAP-TLS", done := true }
  broken := { roles := ["AUSF"], deed := "chooses EAP-TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfStartsEapTls.watch : Watch ausfStartsEapTls where read := onOccasion "receives from the UDM the SUPI and the indicator for EAP-TLS" ausfStartsEapTlsCases

/-! ## EAP-TLS: exchange (33.501 B.2.1.1, steps 7 to 19) -/

def seafPassesEapTlsToTheUeCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["forwards it to the UE in an Authentication Request"] }]

/-- The SEAF is a relay: each request goes to the UE in an Authentication Request. -/
abbrev seafPassesEapTlsToTheUe : Rule (SecurityStep "receives an EAP-Request/EAP-TLS from the AUSF") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["SEAF"]
  applies x := x.inCase seafPassesEapTlsToTheUeCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "forwards it to the UE in an Authentication Request", done := true }
  broken := { roles := ["SEAF"], deed := "forwards it to the UE in an Authentication Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafPassesEapTlsToTheUe.watch : Watch seafPassesEapTlsToTheUe where read := onOccasion "receives an EAP-Request/EAP-TLS from the AUSF" seafPassesEapTlsToTheUeCases

def seafPassesEapTlsToTheAusfCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["forwards it to the AUSF in a Nausf_UEAuthentication_Authenticate Request"] }]

/-- Each response goes to the AUSF in an authentication request of its service. -/
abbrev seafPassesEapTlsToTheAusf : Rule (SecurityStep "receives an EAP-Response/EAP-TLS from a UE") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["SEAF"]
  applies x := x.inCase seafPassesEapTlsToTheAusfCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "forwards it to the AUSF in a Nausf_UEAuthentication_Authenticate Request", done := true }
  broken := { roles := ["SEAF"], deed := "forwards it to the AUSF in a Nausf_UEAuthentication_Authenticate Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafPassesEapTlsToTheAusf.watch : Watch seafPassesEapTlsToTheAusf where read := onOccasion "receives an EAP-Response/EAP-TLS from a UE" seafPassesEapTlsToTheAusfCases

def ueAnswersTheTlsStartCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it chooses EAP-TLS"], deeds := ["replies with an EAP-Response/EAP-TLS with client_hello in an Authentication Response", "indicates the supported TLS versions in the client_hello"] }]

/-- The UE answers with its client hello, which tells the versions of TLS that it supports. -/
abbrev ueAnswersTheTlsStart : Rule (SecurityStep "receives the EAP-Request/EAP-TLS with TLS start") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAnswersTheTlsStartCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it chooses EAP-TLS", true)], deed := "replies with an EAP-Response/EAP-TLS with client_hello in an Authentication Response", done := true }
  broken := { roles := ["UE"], facts := [("it chooses EAP-TLS", true)], deed := "replies with an EAP-Response/EAP-TLS with client_hello in an Authentication Response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAnswersTheTlsStart.watch : Watch ueAnswersTheTlsStart where read := onOccasion "receives the EAP-Request/EAP-TLS with TLS start" ueAnswersTheTlsStartCases

def ausfAnswersTheClientHelloCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["replies with an EAP-Request/EAP-TLS with server_hello and the information elements of the TLS version", "indicates the chosen TLS version in the server_hello"] }]

/-- The AUSF answers with the server hello, where it names the version that it chose, and with what this version asks for besides. -/
abbrev ausfAnswersTheClientHello : Rule (SecurityStep "receives the client_hello of a UE in EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfAnswersTheClientHelloCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "replies with an EAP-Request/EAP-TLS with server_hello and the information elements of the TLS version", done := true }
  broken := { roles := ["AUSF"], deed := "replies with an EAP-Request/EAP-TLS with server_hello and the information elements of the TLS version", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfAnswersTheClientHello.watch : Watch ausfAnswersTheClientHello where read := onOccasion "receives the client_hello of a UE in EAP-TLS" ausfAnswersTheClientHelloCases

def ueAuthenticatesTheServerCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["authenticates the server"] }]

/-- The UE authenticates the server by this message. -/
abbrev ueAuthenticatesTheServer : Rule (SecurityStep "receives the server_hello of the AUSF in EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAuthenticatesTheServerCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "authenticates the server", done := true }
  broken := { roles := ["UE"], deed := "authenticates the server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAuthenticatesTheServer.watch : Watch ueAuthenticatesTheServer where read := onOccasion "receives the server_hello of the AUSF in EAP-TLS" ueAuthenticatesTheServerCases

def ueSendsItsCertificateCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the authentication of the server succeeded"], deeds := ["replies with an EAP-Response/EAP-TLS with client_certificate and the information elements of the TLS version"] }]

/-- After a success, it answers with its certificate and the other elements of the version of TLS. -/
abbrev ueSendsItsCertificate : Rule (SecurityStep "has authenticated the server in EAP-TLS, or failed to") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSendsItsCertificateCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the authentication of the server succeeded", true)], deed := "replies with an EAP-Response/EAP-TLS with client_certificate and the information elements of the TLS version", done := true }
  broken := { roles := ["UE"], facts := [("the authentication of the server succeeded", true)], deed := "replies with an EAP-Response/EAP-TLS with client_certificate and the information elements of the TLS version", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSendsItsCertificate.watch : Watch ueSendsItsCertificate where read := onOccasion "has authenticated the server in EAP-TLS, or failed to" ueSendsItsCertificateCases

def falseServerGetsNoCertificateCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the authentication of the server succeeded"], deeds := ["replies with an EAP-Response/EAP-TLS with client_certificate and the information elements of the TLS version"] }]

/-- A server that it could not authenticate gets no such answer. -/
abbrev falseServerGetsNoCertificate : Rule (SecurityStep "has authenticated the server in EAP-TLS, or failed to") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase falseServerGetsNoCertificateCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the authentication of the server succeeded", false)], deed := "replies with an EAP-Response/EAP-TLS with client_certificate and the information elements of the TLS version", done := false }
  broken := { roles := ["UE"], facts := [("the authentication of the server succeeded", false)], deed := "replies with an EAP-Response/EAP-TLS with client_certificate and the information elements of the TLS version", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def falseServerGetsNoCertificate.watch : Watch falseServerGetsNoCertificate where read := onOccasion "has authenticated the server in EAP-TLS, or failed to" falseServerGetsNoCertificateCases

def ausfAuthenticatesTheClientCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["authenticates the UE based on the message", "verifies that the client certificate belongs to the subscriber identified by the SUPI"] }]

/-- The AUSF authenticates the UE and verifies that the certificate is that of the subscriber with this SUPI. -/
abbrev ausfAuthenticatesTheClient : Rule (SecurityStep "receives the client_certificate of a UE in EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfAuthenticatesTheClientCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "authenticates the UE based on the message", done := true }
  broken := { roles := ["AUSF"], deed := "authenticates the UE based on the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfAuthenticatesTheClient.watch : Watch ausfAuthenticatesTheClient where read := onOccasion "receives the client_certificate of a UE in EAP-TLS" ausfAuthenticatesTheClientCases

def foreignCertificateIsNotAcceptedCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the client certificate belongs to the subscriber identified by the SUPI"], deeds := ["accepts the client certificate"] }]

/-- The certificate of another subscriber is not accepted. -/
abbrev foreignCertificateIsNotAccepted : Rule (SecurityStep "receives the client_certificate of a UE in EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase foreignCertificateIsNotAcceptedCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the client certificate belongs to the subscriber identified by the SUPI", false)], deed := "accepts the client certificate", done := false }
  broken := { roles := ["AUSF"], facts := [("the client certificate belongs to the subscriber identified by the SUPI", false)], deed := "accepts the client certificate", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foreignCertificateIsNotAccepted.watch : Watch foreignCertificateIsNotAccepted where read := onOccasion "receives the client_certificate of a UE in EAP-TLS" foreignCertificateIsNotAcceptedCases

def verifiedClientGoesOnCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the verification succeeded"], deeds := ["sends the next EAP-Request/EAP-TLS with the information elements of the TLS version to the SEAF"] },
   { who := ["AUSF"], no := ["the verification succeeded"], deeds := ["returns an EAP-Failure"] }]

/-- After a success the AUSF goes on with its last request, and otherwise it returns an EAP failure. -/
abbrev verifiedClientGoesOn : Rule (SecurityStep "has verified the message with the client_certificate of a UE in EAP-TLS, or failed to") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase verifiedClientGoesOnCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the verification succeeded", true)], deed := "sends the next EAP-Request/EAP-TLS with the information elements of the TLS version to the SEAF", done := true }
  broken := { roles := ["AUSF"], facts := [("the verification succeeded", true)], deed := "sends the next EAP-Request/EAP-TLS with the information elements of the TLS version to the SEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verifiedClientGoesOn.watch : Watch verifiedClientGoesOn where read := onOccasion "has verified the message with the client_certificate of a UE in EAP-TLS, or failed to" verifiedClientGoesOnCases

def failedClientDoesNotGoOnCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the verification succeeded"], deeds := ["returns an EAP-Failure"] },
   { who := ["AUSF"], no := ["the verification succeeded"], deeds := ["sends the next EAP-Request/EAP-TLS with the information elements of the TLS version to the SEAF"] }]

/-- The failure is not for a UE that passed, nor the next request for one that did not. -/
abbrev failedClientDoesNotGoOn : Rule (SecurityStep "has verified the message with the client_certificate of a UE in EAP-TLS, or failed to") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase failedClientDoesNotGoOnCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the verification succeeded", true)], deed := "returns an EAP-Failure", done := false }
  broken := { roles := ["AUSF"], facts := [("the verification succeeded", true)], deed := "returns an EAP-Failure", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedClientDoesNotGoOn.watch : Watch failedClientDoesNotGoOn where read := onOccasion "has verified the message with the client_certificate of a UE in EAP-TLS, or failed to" failedClientDoesNotGoOnCases

def ueEndsWithAnEmptyMessageCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends an empty EAP-TLS message in an Authentication Response"] }]

/-- The UE answers it with an empty EAP-TLS message. -/
abbrev ueEndsWithAnEmptyMessage : Rule (SecurityStep "receives the last EAP-Request/EAP-TLS of the AUSF") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueEndsWithAnEmptyMessageCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends an empty EAP-TLS message in an Authentication Response", done := true }
  broken := { roles := ["UE"], deed := "sends an empty EAP-TLS message in an Authentication Response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueEndsWithAnEmptyMessage.watch : Watch ueEndsWithAnEmptyMessage where read := onOccasion "receives the last EAP-Request/EAP-TLS of the AUSF" ueEndsWithAnEmptyMessageCases

/-! ## EAP-TLS: end (33.501 B.2.1.1, steps 20 and 21) -/

def ausfEndsEapTlsCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["sends an EAP-Success to the SEAF", "includes the SUPI", "includes the anchor key KSEAF"] }]

/-- The AUSF sends the SEAF the EAP-Success with the SUPI and the anchor key. -/
abbrev ausfEndsEapTls : Rule (SecurityStep "receives the empty EAP-TLS message of a UE that it has verified") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfEndsEapTlsCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "sends an EAP-Success to the SEAF", done := true }
  broken := { roles := ["AUSF"], deed := "sends an EAP-Success to the SEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfEndsEapTls.watch : Watch ausfEndsEapTls where read := onOccasion "receives the empty EAP-TLS message of a UE that it has verified" ausfEndsEapTlsCases

def seafEndsEapTlsCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["forwards the EAP-Success to the UE", "derives KAMF from KSEAF, the ABBA parameter and the SUPI as in A.7", "provides the ngKSI and KAMF to the AMF"] }]

/-- The SEAF passes the EAP-Success to the UE. From KSEAF, the ABBA parameter and the SUPI it derives KAMF as annex A.7 says, and gives it with the ngKSI to the AMF. -/
abbrev seafEndsEapTls : Rule (SecurityStep "receives the EAP-Success of EAP-TLS from the AUSF") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["SEAF"]
  applies x := x.inCase seafEndsEapTlsCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "forwards the EAP-Success to the UE", done := true }
  broken := { roles := ["SEAF"], deed := "forwards the EAP-Success to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafEndsEapTls.watch : Watch seafEndsEapTls where read := onOccasion "receives the EAP-Success of EAP-TLS from the AUSF" seafEndsEapTlsCases

def ueEndsEapTlsCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives EMSK", "derives KAMF from KSEAF, the ABBA parameter and the SUPI as in A.7"] }]

/-- The UE derives the EMSK, and by the same way down KAMF. -/
abbrev ueEndsEapTls : Rule (SecurityStep "receives the EAP-Success of EAP-TLS from the SEAF") where
  sources := [⟨"33.501", "B.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueEndsEapTlsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives EMSK", done := true }
  broken := { roles := ["UE"], deed := "derives EMSK", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueEndsEapTls.watch : Watch ueEndsEapTls where read := onOccasion "receives the EAP-Success of EAP-TLS from the SEAF" ueEndsEapTlsCases

/-! ## Privacy and revocation (33.501 B.2.1.2.2, B.2.2) -/

def tlsPrivacyIsSupportedCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["supports privacy in TLS"] }]

/-- The server then supports privacy, which is part of TLS 1.3 and an option of TLS 1.2. -/
abbrev tlsPrivacyIsSupported : Rule (SecurityStep "serves as EAP-TLS server where the operator provides identifier privacy in the TLS layer") where
  sources := [⟨"33.501", "B.2.1.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase tlsPrivacyIsSupportedCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "supports privacy in TLS", done := true }
  broken := { roles := ["AUSF"], deed := "supports privacy in TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tlsPrivacyIsSupported.watch : Watch tlsPrivacyIsSupported where read := onOccasion "serves as EAP-TLS server where the operator provides identifier privacy in the TLS layer" tlsPrivacyIsSupportedCases

def nasDoesNotUndoTlsPrivacyCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the username part is omitted from the NAI"], deeds := ["uses the null-scheme"] }]

/-- The SUCI that goes in NAS is then not made by the null scheme from the full NAI, which would show what TLS hides. The null scheme would do no harm to a NAI without the username. -/
abbrev nasDoesNotUndoTlsPrivacy : Rule (SecurityStep "calculates its SUCI where the operator provides identifier privacy in the TLS layer") where
  sources := [⟨"33.501", "B.2.1.2.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase nasDoesNotUndoTlsPrivacyCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the username part is omitted from the NAI", false)], deed := "uses the null-scheme", done := false }
  broken := { roles := ["UE"], facts := [("the username part is omitted from the NAI", false)], deed := "uses the null-scheme", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasDoesNotUndoTlsPrivacy.watch : Watch nasDoesNotUndoTlsPrivacy where read := onOccasion "calculates its SUCI where the operator provides identifier privacy in the TLS layer" nasDoesNotUndoTlsPrivacyCases

def nullSchemeMayHaveAnEmptyNameCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the username part is omitted from the NAI"], deeds := ["uses the null-scheme"] }]

/-- With only the realm, the null scheme can be used. -/
abbrev nullSchemeMayHaveAnEmptyName : Rule (SecurityStep "calculates its SUCI where the operator provides identifier privacy in the TLS layer") where
  sources := [⟨"33.501", "B.2.1.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase nullSchemeMayHaveAnEmptyNameCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the username part is omitted from the NAI", true)], deed := "uses the null-scheme", done := true }
  broken := { roles := ["UE"], facts := [("the username part is omitted from the NAI", true)], deed := "uses the null-scheme", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullSchemeMayHaveAnEmptyName.watch : Watch nullSchemeMayHaveAnEmptyName where read := onOccasion "calculates its SUCI where the operator provides identifier privacy in the TLS layer" nullSchemeMayHaveAnEmptyNameCases

def certificateWaitsForTlsCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends a TLS certificate message without certificate first", "sends its client certificate after TLS is set up"] }]

/-- As RFC 5216 2.1.4 has it, the UE first sends an empty certificate, and the true one once TLS is set up. -/
abbrev certificateWaitsForTls : Rule (SecurityStep "sends its client certificate in EAP-TLS with TLS 1.2 where the operator provides identifier privacy in the TLS layer") where
  sources := [⟨"33.501", "B.2.1.2.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase certificateWaitsForTlsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends a TLS certificate message without certificate first", done := true }
  broken := { roles := ["UE"], deed := "sends a TLS certificate message without certificate first", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def certificateWaitsForTls.watch : Watch certificateWaitsForTls where read := onOccasion "sends its client certificate in EAP-TLS with TLS 1.2 where the operator provides identifier privacy in the TLS layer" certificateWaitsForTlsCases

def certificateIsNotInClearCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends its client certificate in cleartext"] }]

/-- The certificate does not go over the air in clear. -/
abbrev certificateIsNotInClear : Rule (SecurityStep "sends its client certificate in EAP-TLS with TLS 1.2 where the operator provides identifier privacy in the TLS layer") where
  sources := [⟨"33.501", "B.2.1.2.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase certificateIsNotInClearCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "sends its client certificate in cleartext", done := false }
  broken := { roles := ["UE"], deed := "sends its client certificate in cleartext", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def certificateIsNotInClear.watch : Watch certificateIsNotInClear where read := onOccasion "sends its client certificate in EAP-TLS with TLS 1.2 where the operator provides identifier privacy in the TLS layer" certificateIsNotInClearCases

def staplingMayBeSupportedCases : List SecurityCase :=
  [{ who := ["UE", "AUSF"], deeds := ["supports Certificate Status Requests of RFC 6066"] }]

/-- Peers and servers may support the certificate status requests of RFC 6066. -/
abbrev staplingMayBeSupported : Rule (SecurityStep "declares what it supports for EAP-TLS") where
  sources := [⟨"33.501", "B.2.2"⟩]
  strength := .may
  actors := ["UE", "AUSF"]
  applies x := x.inCase staplingMayBeSupportedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "supports Certificate Status Requests of RFC 6066", done := true }
  broken := { roles := ["UE"], deed := "supports Certificate Status Requests of RFC 6066", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staplingMayBeSupported.watch : Watch staplingMayBeSupported where read := onOccasion "declares what it supports for EAP-TLS" staplingMayBeSupportedCases

def revokedListsMayBeSentCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["updates the CRLs to the AUSFs periodically"] }]

/-- The UDM, as ARPF, may update the AUSFs with its lists at intervals. -/
abbrev revokedListsMayBeSent : Rule (SecurityStep "maintains the lists of revoked subscriber certificates") where
  sources := [⟨"33.501", "B.2.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase revokedListsMayBeSentCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "updates the CRLs to the AUSFs periodically", done := true }
  broken := { roles := ["UDM"], deed := "updates the CRLs to the AUSFs periodically", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revokedListsMayBeSent.watch : Watch revokedListsMayBeSent where read := onOccasion "maintains the lists of revoked subscriber certificates" revokedListsMayBeSentCases

def revokedListsMayBeStoredCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["stores the CRLs locally"] }]

/-- The AUSF may store them. -/
abbrev revokedListsMayBeStored : Rule (SecurityStep "receives the lists of revoked subscriber certificates") where
  sources := [⟨"33.501", "B.2.2"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.inCase revokedListsMayBeStoredCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "stores the CRLs locally", done := true }
  broken := { roles := ["AUSF"], deed := "stores the CRLs locally", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revokedListsMayBeStored.watch : Watch revokedListsMayBeStored where read := onOccasion "receives the lists of revoked subscriber certificates" revokedListsMayBeStoredCases

def statusMayBeAskedOnlineCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the UDM/ARPF supports OCSP"], deeds := ["checks the certificate status online"] }]

/-- If the UDM supports OCSP, the AUSF may ask for the status of the certificate online. -/
abbrev statusMayBeAskedOnline : Rule (SecurityStep "checks a subscriber certificate in EAP-TLS") where
  sources := [⟨"33.501", "B.2.2"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.inCase statusMayBeAskedOnlineCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the UDM/ARPF supports OCSP", true)], deed := "checks the certificate status online", done := true }
  broken := { roles := ["AUSF"], facts := [("the UDM/ARPF supports OCSP", true)], deed := "checks the certificate status online", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusMayBeAskedOnline.watch : Watch statusMayBeAskedOnline where read := onOccasion "checks a subscriber certificate in EAP-TLS" statusMayBeAskedOnlineCases

end FiveG.Security
