import FiveG.Security.Events

/-! Security of a UE that moves between EPS and the 5G system: in general, in idle mode, without N26, and how the context of one system is mapped to the other (33.501 8.1, 8.2, 8.5 to 8.7). `KASME'` and `KAMF'` are the keys of a mapped context.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## interworking with EPS in general, and without N26 (33.501 8.1 and 8.7) -/

def dualModeKeepsTwoContextsCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it operates in Dual Registration mode"], deeds := ["maintains and uses independently an EPS security context and a 5G security context"] },
   { who := ["UE"], so := ["it operates in Dual Registration mode", "the target system is EPS"], deeds := ["takes its EPS security context into use", "applies the security mechanisms of 33.401"] },
   { who := ["UE"], so := ["it operates in Dual Registration mode", "the target system is the 5GS"], deeds := ["takes its 5G security context into use", "applies the security mechanisms of 33.501"] }]

/-- A UE in dual registration keeps a context for each system, apart from the other, and takes that of the target system, with the mechanisms of 33.401 or of 33.501. -/
abbrev dualModeKeepsTwoContexts : Rule (SecurityStep "moves between EPS and the 5G system") where
  sources := [⟨"33.501", "8.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dualModeKeepsTwoContextsCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it operates in Dual Registration mode", true)], deed := "maintains and uses independently an EPS security context and a 5G security context", done := true }
  broken := { roles := ["UE"], facts := [("it operates in Dual Registration mode", true)], deed := "maintains and uses independently an EPS security context and a 5G security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dualModeKeepsTwoContexts.watch : Watch dualModeKeepsTwoContexts where read := onOccasion "moves between EPS and the 5G system" dualModeKeepsTwoContextsCases

def singleModeFollowsTheClauseCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it operates in Single Registration mode"], deeds := ["applies the security mechanisms of 8.2 to 8.7"] }]

/-- In single registration, with N26 or without, the mechanisms of 8.2 to 8.7 apply. -/
abbrev singleModeFollowsTheClause : Rule (SecurityStep "moves between EPS and the 5G system") where
  sources := [⟨"33.501", "8.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase singleModeFollowsTheClauseCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it operates in Single Registration mode", true)], deed := "applies the security mechanisms of 8.2 to 8.7", done := true }
  broken := { roles := ["UE"], facts := [("it operates in Single Registration mode", true)], deed := "applies the security mechanisms of 8.2 to 8.7", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleModeFollowsTheClause.watch : Watch singleModeFollowsTheClause where read := onOccasion "moves between EPS and the 5G system" singleModeFollowsTheClauseCases

def udmMayAuthenticateAfterAMoveCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["triggers the procedure of 6.1.5 by its local authentication policy"] }]

/-- The UDM may have the UE authenticated as in 6.1.5, if the policy of the operator says so. -/
abbrev udmMayAuthenticateAfterAMove : Rule (SecurityStep "registers a UE that comes from EPS, as the UDM") where
  sources := [⟨"33.501", "8.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayAuthenticateAfterAMoveCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "triggers the procedure of 6.1.5 by its local authentication policy", done := true }
  broken := { roles := ["UDM"], deed := "triggers the procedure of 6.1.5 by its local authentication policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayAuthenticateAfterAMove.watch : Watch udmMayAuthenticateAfterAMove where read := onOccasion "registers a UE that comes from EPS, as the UDM" udmMayAuthenticateAfterAMoveCases

def ownContextServesWithoutN26Cases : List SecurityCase :=
  [{ who := ["UE"], so := ["the target system is EPS", "it has a current EPS NAS security context"], deeds := ["starts using its EPS security context as in 33.401"] },
   { who := ["UE"], so := ["the target system is the 5GS", "it has a current 5G NAS security context"], deeds := ["starts using its 5G NAS security context"] }]

/-- The UE starts to use the context that it has for the target system, if it has a current one. -/
abbrev ownContextServesWithoutN26 : Rule (SecurityStep "moves without the N26 interface in single-registration mode") where
  sources := [⟨"33.501", "8.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ownContextServesWithoutN26Cases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the target system is EPS", true), ("it has a current EPS NAS security context", true)], deed := "starts using its EPS security context as in 33.401", done := true }
  broken := { roles := ["UE"], facts := [("the target system is EPS", true), ("it has a current EPS NAS security context", true)], deed := "starts using its EPS security context as in 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownContextServesWithoutN26.watch : Watch ownContextServesWithoutN26 where read := onOccasion "moves without the N26 interface in single-registration mode" ownContextServesWithoutN26Cases

/-! ## idle mode mobility from EPS to the 5G system: the request (33.501 8.2) -/

def nativeContextReturnsFromEpsCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["discards any mapped 5G security context"] },
   { who := ["UE"], so := ["it has a native non-current 5G context"], deeds := ["makes its native non-current 5G context the current one"] }]

/-- The UE discards a mapped 5G security context. A native one that was not current becomes the current one. -/
abbrev nativeContextReturnsFromEps : Rule (SecurityStep "registers after an idle mode mobility from EPS to 5GS over N26") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nativeContextReturnsFromEpsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "discards any mapped 5G security context", done := true }
  broken := { roles := ["UE"], deed := "discards any mapped 5G security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeContextReturnsFromEps.watch : Watch nativeContextReturnsFromEps where read := onOccasion "registers after an idle mode mobility from EPS to 5GS over N26" nativeContextReturnsFromEpsCases

def epsRegistrationNamesItsContextsCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["includes the UE 5G security capability", "includes the mapped 5G GUTI"] },
   { who := ["UE"], so := ["it has a current 5G security context"], deeds := ["includes the 5G GUTI and the ngKSI that identify its current 5G security context"] }]

/-- The Registration Request gives the 5G security capability of the UE and the 5G-GUTI mapped from EPS, and also the 5G-GUTI and the ngKSI of a current 5G security context. -/
abbrev epsRegistrationNamesItsContexts : Rule (SecurityStep "registers after an idle mode mobility from EPS to 5GS over N26") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase epsRegistrationNamesItsContextsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "includes the UE 5G security capability", done := true }
  broken := { roles := ["UE"], deed := "includes the UE 5G security capability", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsRegistrationNamesItsContexts.watch : Watch epsRegistrationNamesItsContexts where read := onOccasion "registers after an idle mode mobility from EPS to 5GS over N26" epsRegistrationNamesItsContextsCases

def currentContextProtectsTheRequestCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it has a current 5G security context"], deeds := ["protects the integrity of the Registration Request with its current 5G NAS security context as over 3GPP access"] }]

/-- This current context protects the integrity of the request, as over 3GPP access. -/
abbrev currentContextProtectsTheRequest : Rule (SecurityStep "registers after an idle mode mobility from EPS to 5GS over N26") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase currentContextProtectsTheRequestCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it has a current 5G security context", true)], deed := "protects the integrity of the Registration Request with its current 5G NAS security context as over 3GPP access", done := true }
  broken := { roles := ["UE"], facts := [("it has a current 5G security context", true)], deed := "protects the integrity of the Registration Request with its current 5G NAS security context as over 3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentContextProtectsTheRequest.watch : Watch currentContextProtectsTheRequest where read := onOccasion "registers after an idle mode mobility from EPS to 5GS over N26" currentContextProtectsTheRequestCases

def requestWithoutContextIsPlainCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it has a current 5G security context"], deeds := ["sends the Registration Request with integrity protection"] }]

/-- Without a current 5G security context, the request has no integrity protection. -/
abbrev requestWithoutContextIsPlain : Rule (SecurityStep "registers after an idle mode mobility from EPS to 5GS over N26") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestWithoutContextIsPlainCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it has a current 5G security context", false)], deed := "sends the Registration Request with integrity protection", done := false }
  broken := { roles := ["UE"], facts := [("it has a current 5G security context", false)], deed := "sends the Registration Request with integrity protection", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestWithoutContextIsPlain.watch : Watch requestWithoutContextIsPlain where read := onOccasion "registers after an idle mode mobility from EPS to 5GS over N26" requestWithoutContextIsPlainCases

def requestHoldsTheEpsRequestCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["includes a TAU request or ATTACH request in the Registration Request", "protects the integrity of the enclosed request with the EPS NAS security context shared with the source MME", "increments its stored uplink EPS NAS COUNT by one"] }]

/-- Inside is a TAU or ATTACH request, protected as an LTE NAS message with the context shared with the source MME; the uplink EPS NAS COUNT then goes up by one. -/
abbrev requestHoldsTheEpsRequest : Rule (SecurityStep "registers after an idle mode mobility from EPS to 5GS over N26") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestHoldsTheEpsRequestCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "includes a TAU request or ATTACH request in the Registration Request", done := true }
  broken := { roles := ["UE"], deed := "includes a TAU request or ATTACH request in the Registration Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHoldsTheEpsRequest.watch : Watch requestHoldsTheEpsRequest where read := onOccasion "registers after an idle mode mobility from EPS to 5GS over N26" requestHoldsTheEpsRequestCases

/-! ## idle mode mobility from EPS to the 5G system: the network (33.501 8.2) -/

def amfAsksTheMmeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["interacts with the MME identified by the mapped 5G GUTI to retrieve the UE context", "includes the enclosed TAU request or ATTACH request in the Context Request"] }]

/-- The AMF asks the MME that the mapped 5G-GUTI names for the context of the UE, and gives it the enclosed request. -/
abbrev amfAsksTheMme : Rule (SecurityStep "receives a Registration Request of a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfAsksTheMmeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "interacts with the MME identified by the mapped 5G GUTI to retrieve the UE context", done := true }
  broken := { roles := ["AMF"], deed := "interacts with the MME identified by the mapped 5G GUTI to retrieve the UE context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAsksTheMme.watch : Watch amfAsksTheMme where read := onOccasion "receives a Registration Request of a UE that comes from EPS in idle mode" amfAsksTheMmeCases

def amfVerifiesWithTheNativeContextCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it obtained the 5G security context identified by the 5G GUTI"], deeds := ["verifies the integrity of the Registration Request"] },
   { who := ["AMF"], so := ["it obtained the 5G security context identified by the 5G GUTI", "the integrity of the Registration Request is valid"], deeds := ["disposes of the EPS security parameters received from the source MME"] }]

/-- With the 5G security context of the 5G-GUTI, the AMF verifies the request. If it is right, the AMF drops the EPS security parameters from the MME. -/
abbrev amfVerifiesWithTheNativeContext : Rule (SecurityStep "receives a Registration Request of a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfVerifiesWithTheNativeContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it obtained the 5G security context identified by the 5G GUTI", true)], deed := "verifies the integrity of the Registration Request", done := true }
  broken := { roles := ["AMF"], facts := [("it obtained the 5G security context identified by the 5G GUTI", true)], deed := "verifies the integrity of the Registration Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfVerifiesWithTheNativeContext.watch : Watch amfVerifiesWithTheNativeContext where read := onOccasion "receives a Registration Request of a UE that comes from EPS in idle mode" amfVerifiesWithTheNativeContextCases

def unverifiedRequestIsUnprotectedCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it obtained the 5G security context identified by the 5G GUTI"], deeds := ["treats the Registration Request as unprotected"] },
   { who := ["AMF"], so := ["it obtained the 5G security context identified by the 5G GUTI"], no := ["the integrity of the Registration Request is valid"], deeds := ["treats the Registration Request as unprotected"] }]

/-- Without the context, or after a failed check, the request counts as unprotected. -/
abbrev unverifiedRequestIsUnprotected : Rule (SecurityStep "receives a Registration Request of a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unverifiedRequestIsUnprotectedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it obtained the 5G security context identified by the 5G GUTI", false)], deed := "treats the Registration Request as unprotected", done := true }
  broken := { roles := ["AMF"], facts := [("it obtained the 5G security context identified by the 5G GUTI", false)], deed := "treats the Registration Request as unprotected", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unverifiedRequestIsUnprotected.watch : Watch unverifiedRequestIsUnprotected where read := onOccasion "receives a Registration Request of a UE that comes from EPS in idle mode" unverifiedRequestIsUnprotectedCases

def amfMayMapOrAuthenticateCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it obtained the 5G security context identified by the 5G GUTI"], deeds := ["derives a mapped 5G security context from the EPS context as in 8.6.2", "initiates a primary authentication to create a new native 5G security context"] },
   { who := ["AMF"], so := ["it obtained the 5G security context identified by the 5G GUTI"], no := ["the integrity of the Registration Request is valid"], deeds := ["derives a mapped 5G security context from the EPS context as in 8.6.2", "initiates a primary authentication to create a new native 5G security context"] }]

/-- The AMF may then either map the EPS context as in 8.6.2, or authenticate the UE to have a new native context. -/
abbrev amfMayMapOrAuthenticate : Rule (SecurityStep "receives a Registration Request of a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayMapOrAuthenticateCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it obtained the 5G security context identified by the 5G GUTI", false)], deed := "derives a mapped 5G security context from the EPS context as in 8.6.2", done := true }
  broken := { roles := ["AMF"], facts := [("it obtained the 5G security context identified by the 5G GUTI", false)], deed := "derives a mapped 5G security context from the EPS context as in 8.6.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayMapOrAuthenticate.watch : Watch amfMayMapOrAuthenticate where read := onOccasion "receives a Registration Request of a UE that comes from EPS in idle mode" amfMayMapOrAuthenticateCases

def verifiedRequestIsNotMappedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it obtained the 5G security context identified by the 5G GUTI", "the integrity of the Registration Request is valid"], deeds := ["derives a mapped 5G security context from the EPS context as in 8.6.2"] }]

/-- After a successful check with the native context, the EPS parameters are gone, and no context is mapped from them. -/
abbrev verifiedRequestIsNotMapped : Rule (SecurityStep "receives a Registration Request of a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase verifiedRequestIsNotMappedCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it obtained the 5G security context identified by the 5G GUTI", true), ("the integrity of the Registration Request is valid", true)], deed := "derives a mapped 5G security context from the EPS context as in 8.6.2", done := false }
  broken := { roles := ["AMF"], facts := [("it obtained the 5G security context identified by the 5G GUTI", true), ("the integrity of the Registration Request is valid", true)], deed := "derives a mapped 5G security context from the EPS context as in 8.6.2", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verifiedRequestIsNotMapped.watch : Watch verifiedRequestIsNotMapped where read := onOccasion "receives a Registration Request of a UE that comes from EPS in idle mode" verifiedRequestIsNotMappedCases

def homeMayAskForTheAuthenticationCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the home network triggers the authentication"], deeds := ["performs the primary authentication as in 6.1.5"] }]

/-- If the home network triggers it, the AMF runs the authentication of 6.1.5. -/
abbrev homeMayAskForTheAuthentication : Rule (SecurityStep "receives a Registration Request of a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase homeMayAskForTheAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the home network triggers the authentication", true)], deed := "performs the primary authentication as in 6.1.5", done := true }
  broken := { roles := ["AMF"], facts := [("the home network triggers the authentication", true)], deed := "performs the primary authentication as in 6.1.5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeMayAskForTheAuthentication.watch : Watch homeMayAskForTheAuthentication where read := onOccasion "receives a Registration Request of a UE that comes from EPS in idle mode" homeMayAskForTheAuthenticationCases

def mmeVerifiesTheRequestCases : List SecurityCase :=
  [{ who := ["MME"], deeds := ["verifies the request with the stored UE security context"] },
   { who := ["MME"], so := ["the verification of the request is successful"], deeds := ["sends the AMF the UE context"] }]

/-- The MME verifies the enclosed request with its stored context, and gives the AMF the context of the UE if it is right. -/
abbrev mmeVerifiesTheRequest : Rule (SecurityStep "receives a Context Request with an enclosed TAU or ATTACH request") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeVerifiesTheRequestCases
  demands x := x.done = true
  respected := { roles := ["MME"], deed := "verifies the request with the stored UE security context", done := true }
  broken := { roles := ["MME"], deed := "verifies the request with the stored UE security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeVerifiesTheRequest.watch : Watch mmeVerifiesTheRequest where read := onOccasion "receives a Context Request with an enclosed TAU or ATTACH request" mmeVerifiesTheRequestCases

def mmeGivesNothingOtherwiseCases : List SecurityCase :=
  [{ who := ["MME"], no := ["the verification of the request is successful"], deeds := ["sends the AMF the UE context"] }]

/-- If it is wrong, it does not. -/
abbrev mmeGivesNothingOtherwise : Rule (SecurityStep "receives a Context Request with an enclosed TAU or ATTACH request") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeGivesNothingOtherwiseCases
  demands x := x.done = false
  respected := { roles := ["MME"], facts := [("the verification of the request is successful", false)], deed := "sends the AMF the UE context", done := false }
  broken := { roles := ["MME"], facts := [("the verification of the request is successful", false)], deed := "sends the AMF the UE context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeGivesNothingOtherwise.watch : Watch mmeGivesNothingOtherwise where read := onOccasion "receives a Context Request with an enclosed TAU or ATTACH request" mmeGivesNothingOtherwiseCases

def mappedContextIsSetUpCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sets the ngKSI and the uplink and downlink 5G NAS COUNTs as in 8.6.2", "stores the selected EPS NAS security algorithms in the mapped 5G security context"] },
   { who := ["AMF"], so := ["the Registration Request contains a TAU request or ATTACH request"], deeds := ["derives KAMF' from KASME with the uplink EPS NAS COUNT of the enclosed request"] }]

/-- The ngKSI and the NAS COUNTs of the mapped context are as in 8.6.2. KAMF' takes the uplink EPS NAS COUNT of the enclosed request. The EPS algorithms selected go in the context. -/
abbrev mappedContextIsSetUp : Rule (SecurityStep "derives a mapped 5G security context for a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase mappedContextIsSetUpCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sets the ngKSI and the uplink and downlink 5G NAS COUNTs as in 8.6.2", done := true }
  broken := { roles := ["AMF"], deed := "sets the ngKSI and the uplink and downlink 5G NAS COUNTs as in 8.6.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedContextIsSetUp.watch : Watch mappedContextIsSetUp where read := onOccasion "derives a mapped 5G security context for a UE that comes from EPS in idle mode" mappedContextIsSetUpCases

def mappedContextIsToldToTheUeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["includes the ngKSI in the NAS Security Mode Command", "includes the selected EPS NAS security algorithms in the NAS Security Mode Command"] }]

/-- The security mode command gives the UE the ngKSI, which leads it to the EPS context behind the key, and the EPS algorithms. -/
abbrev mappedContextIsToldToTheUe : Rule (SecurityStep "derives a mapped 5G security context for a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase mappedContextIsToldToTheUeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "includes the ngKSI in the NAS Security Mode Command", done := true }
  broken := { roles := ["AMF"], deed := "includes the ngKSI in the NAS Security Mode Command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedContextIsToldToTheUe.watch : Watch mappedContextIsToldToTheUe where read := onOccasion "derives a mapped 5G security context for a UE that comes from EPS in idle mode" mappedContextIsToldToTheUeCases

def newContextNeedsACommandCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["a mapped 5G security context is created"], deeds := ["activates the resulting 5G security context by a NAS SMC procedure"] },
   { who := ["AMF"], so := ["the native 5G security context has been changed"], deeds := ["activates the resulting 5G security context by a NAS SMC procedure"] }]

/-- A mapped context, or a native one with another KAMF or other algorithms, is activated by a NAS SMC procedure. -/
abbrev newContextNeedsACommand : Rule (SecurityStep "goes on with the registration of a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newContextNeedsACommandCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("a mapped 5G security context is created", true)], deed := "activates the resulting 5G security context by a NAS SMC procedure", done := true }
  broken := { roles := ["AMF"], facts := [("a mapped 5G security context is created", true)], deed := "activates the resulting 5G security context by a NAS SMC procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newContextNeedsACommand.watch : Watch newContextNeedsACommand where read := onOccasion "goes on with the registration of a UE that comes from EPS in idle mode" newContextNeedsACommandCases

def unchangedContextMayGoOnCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it wants to continue with the native context that protected the Registration Request"], no := ["a mapped 5G security context is created", "the native 5G security context has been changed"], deeds := ["skips the NAS SMC procedure and sends the Registration Accept protected with the native 5G security context"] }]

/-- An AMF that goes on with the native context of the request may leave this procedure out, and send the Registration Accept protected with that context. -/
abbrev unchangedContextMayGoOn : Rule (SecurityStep "goes on with the registration of a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase unchangedContextMayGoOnCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it wants to continue with the native context that protected the Registration Request", true), ("a mapped 5G security context is created", false), ("the native 5G security context has been changed", false)], deed := "skips the NAS SMC procedure and sends the Registration Accept protected with the native 5G security context", done := true }
  broken := { roles := ["AMF"], facts := [("it wants to continue with the native context that protected the Registration Request", true), ("a mapped 5G security context is created", false), ("the native 5G security context has been changed", false)], deed := "skips the NAS SMC procedure and sends the Registration Accept protected with the native 5G security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unchangedContextMayGoOn.watch : Watch unchangedContextMayGoOn where read := onOccasion "goes on with the registration of a UE that comes from EPS in idle mode" unchangedContextMayGoOnCases

def changedContextDoesNotGoOnCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["a mapped 5G security context is created"], deeds := ["skips the NAS SMC procedure and sends the Registration Accept protected with the native 5G security context"] },
   { who := ["AMF"], so := ["the native 5G security context has been changed"], deeds := ["skips the NAS SMC procedure and sends the Registration Accept protected with the native 5G security context"] }]

/-- With a mapped or a changed context, it does not leave the procedure out. -/
abbrev changedContextDoesNotGoOn : Rule (SecurityStep "goes on with the registration of a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase changedContextDoesNotGoOnCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("a mapped 5G security context is created", true)], deed := "skips the NAS SMC procedure and sends the Registration Accept protected with the native 5G security context", done := false }
  broken := { roles := ["AMF"], facts := [("a mapped 5G security context is created", true)], deed := "skips the NAS SMC procedure and sends the Registration Accept protected with the native 5G security context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedContextDoesNotGoOn.watch : Watch changedContextDoesNotGoOn where read := onOccasion "goes on with the registration of a UE that comes from EPS in idle mode" changedContextDoesNotGoOnCases

def ueMapsItsContextCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the type of the ngKSI indicates a mapped security context"], deeds := ["identifies the EPS security context by the value of the ngKSI", "derives the mapped 5G security context as in 8.6.2", "activates the mapped 5G security context to verify the integrity of the command as over 3GPP access"] }]

/-- If the type of the ngKSI says mapped, its value tells the UE from which EPS context to derive the 5G one, as in 8.6.2; the UE activates it to verify the command. -/
abbrev ueMapsItsContext : Rule (SecurityStep "receives a NAS Security Mode Command after a move from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueMapsItsContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the type of the ngKSI indicates a mapped security context", true)], deed := "identifies the EPS security context by the value of the ngKSI", done := true }
  broken := { roles := ["UE"], facts := [("the type of the ngKSI indicates a mapped security context", true)], deed := "identifies the EPS security context by the value of the ngKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMapsItsContext.watch : Watch ueMapsItsContext where read := onOccasion "receives a NAS Security Mode Command after a move from EPS in idle mode" ueMapsItsContextCases

def acceptHasTheRightContextCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["a NAS SMC activated a new mapped 5G security context"], deeds := ["protects the message with the new mapped 5G security context as over 3GPP access"] },
   { who := ["AMF"], so := ["a NAS SMC activated a new native 5G security context"], deeds := ["protects the message with the new native 5G security context as over 3GPP access"] },
   { who := ["AMF"], no := ["a NAS SMC activated a new mapped 5G security context", "a NAS SMC activated a new native 5G security context"], deeds := ["protects the message with the current native 5G security context"] }]

/-- The accept is protected with the context that the security mode procedure activated, mapped or native, and without one with the current native context. -/
abbrev acceptHasTheRightContext : Rule (SecurityStep "sends the Registration Accept to a UE that comes from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase acceptHasTheRightContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("a NAS SMC activated a new mapped 5G security context", true)], deed := "protects the message with the new mapped 5G security context as over 3GPP access", done := true }
  broken := { roles := ["AMF"], facts := [("a NAS SMC activated a new mapped 5G security context", true)], deed := "protects the message with the new mapped 5G security context as over 3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptHasTheRightContext.watch : Watch acceptHasTheRightContext where read := onOccasion "sends the Registration Accept to a UE that comes from EPS in idle mode" acceptHasTheRightContextCases

def initialKgnbAfterTheMoveCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["derives KgNB as in A.9", "uses the start value of the uplink 5G NAS COUNT that protects the NAS Security Mode Complete", "sets the access type distinguisher to 3GPP access"] },
   { who := ["UE"], so := ["it has received an AS SMC message"], deeds := ["derives KgNB as in A.9", "uses the start value of the uplink 5G NAS COUNT that protects the NAS Security Mode Complete", "sets the access type distinguisher to 3GPP access"] }]

/-- The AMF that chooses to derive an initial KgNB, and the UE that gets an AS security mode command, derive it as in A.9, for 3GPP access, from the uplink NAS COUNT at which the NAS Security Mode Complete started. -/
abbrev initialKgnbAfterTheMove : Rule (SecurityStep "derives an initial KgNB from a new KAMF after a move from EPS in idle mode") where
  sources := [⟨"33.501", "8.2"⟩]
  strength := .must
  actors := ["AMF", "UE"]
  applies x := x.inCase initialKgnbAfterTheMoveCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "derives KgNB as in A.9", done := true }
  broken := { roles := ["AMF"], deed := "derives KgNB as in A.9", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialKgnbAfterTheMove.watch : Watch initialKgnbAfterTheMove where read := onOccasion "derives an initial KgNB from a new KAMF after a move from EPS in idle mode" initialKgnbAfterTheMoveCases

/-! ## idle mode mobility from the 5G system to EPS (33.501 8.5) -/

def tauNamesTheFiveGContextCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends the MME the request with a mapped EPS GUTI derived from the 5G GUTI", "includes its EPS security capabilities", "includes the ngKSI of the 5G security context in the eKSI parameter"] }]

/-- The request gives the MME a GUTI of EPS mapped from the 5G-GUTI, the EPS security capabilities, and the ngKSI of the 5G context in the place of the eKSI. -/
abbrev tauNamesTheFiveGContext : Rule (SecurityStep "moves from 5GS to EPS in idle mode by a TAU or an Initial Attach") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tauNamesTheFiveGContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends the MME the request with a mapped EPS GUTI derived from the 5G GUTI", done := true }
  broken := { roles := ["UE"], deed := "sends the MME the request with a mapped EPS GUTI derived from the 5G GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tauNamesTheFiveGContext.watch : Watch tauNamesTheFiveGContext where read := onOccasion "moves from 5GS to EPS in idle mode by a TAU or an Initial Attach" tauNamesTheFiveGContextCases

def tauIsProtectedLikeFiveGNasCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["protects the integrity of the request with the current 5G NAS security context identified by this 5G GUTI", "computes the NAS MAC as for a 5G NAS message over 3GPP access", "uses the 5G uplink NAS COUNT for the integrity protection", "increases the stored uplink NAS COUNT of 3GPP access"] }]

/-- The integrity of the request is protected as for a 5G NAS message over 3GPP access, by the context of this 5G-GUTI and its uplink NAS COUNT, which then goes up. -/
abbrev tauIsProtectedLikeFiveGNas : Rule (SecurityStep "moves from 5GS to EPS in idle mode by a TAU or an Initial Attach") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tauIsProtectedLikeFiveGNasCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "protects the integrity of the request with the current 5G NAS security context identified by this 5G GUTI", done := true }
  broken := { roles := ["UE"], deed := "protects the integrity of the request with the current 5G NAS security context identified by this 5G GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tauIsProtectedLikeFiveGNas.watch : Watch tauIsProtectedLikeFiveGNas where read := onOccasion "moves from 5GS to EPS in idle mode by a TAU or an Initial Attach" tauIsProtectedLikeFiveGNasCases

def ueMapsToEpsAtOnceCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives a mapped EPS NAS security context as in 8.6.1", "selects the EPS algorithms received in an earlier NAS SMC from the AMF", "activates the mapped EPS security context immediately for the accept of the MME"] }]

/-- The UE derives the mapped EPS context as in 8.6.1, with the EPS algorithms from an earlier security mode command, and has it active before the accept comes. -/
abbrev ueMapsToEpsAtOnce : Rule (SecurityStep "moves from 5GS to EPS in idle mode by a TAU or an Initial Attach") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueMapsToEpsAtOnceCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives a mapped EPS NAS security context as in 8.6.1", done := true }
  broken := { roles := ["UE"], deed := "derives a mapped EPS NAS security context as in 8.6.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMapsToEpsAtOnce.watch : Watch ueMapsToEpsAtOnce where read := onOccasion "moves from 5GS to EPS in idle mode by a TAU or an Initial Attach" ueMapsToEpsAtOnceCases

def mmeForwardsTheRequestCases : List SecurityCase :=
  [{ who := ["MME"], deeds := ["obtains the AMF address from the mapped EPS GUTI", "forwards the complete request, with the eKSI, the NAS-MAC and the mapped EPS GUTI, in the Context Request"] }]

/-- The MME finds the AMF by the mapped GUTI, and forwards the whole request to it. -/
abbrev mmeForwardsTheRequest : Rule (SecurityStep "receives a TAU or ATTACH request of a UE that comes from 5GS in idle mode") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeForwardsTheRequestCases
  demands x := x.done = true
  respected := { roles := ["MME"], deed := "obtains the AMF address from the mapped EPS GUTI", done := true }
  broken := { roles := ["MME"], deed := "obtains the AMF address from the mapped EPS GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeForwardsTheRequest.watch : Watch mmeForwardsTheRequest where read := onOccasion "receives a TAU or ATTACH request of a UE that comes from 5GS in idle mode" mmeForwardsTheRequestCases

def amfVerifiesTheTauCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["identifies the 5G NAS security context by the value field of the eKSI", "verifies the request as a 5G NAS message received over 3GPP access"] }]

/-- The AMF finds the 5G NAS security context by the eKSI, and verifies the request with it as if it were a 5G NAS message. -/
abbrev amfVerifiesTheTau : Rule (SecurityStep "receives a Context Request from an MME for a UE that moved to EPS in idle mode") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfVerifiesTheTauCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "identifies the 5G NAS security context by the value field of the eKSI", done := true }
  broken := { roles := ["AMF"], deed := "identifies the 5G NAS security context by the value field of the eKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfVerifiesTheTau.watch : Watch amfVerifiesTheTau where read := onOccasion "receives a Context Request from an MME for a UE that moved to EPS in idle mode" amfVerifiesTheTauCases

def amfGivesAMappedContextCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the verification of the enclosed request is successful"], deeds := ["derives a mapped EPS NAS security context as in 8.6.1", "sets the EPS NAS algorithms to those indicated to the UE in a NAS SMC", "includes the mapped EPS NAS security context in the Context Response"] }]

/-- If the request is right, it derives the mapped EPS context as in 8.6.1, with the algorithms that it told the UE in a security mode command, and sends it to the MME. -/
abbrev amfGivesAMappedContext : Rule (SecurityStep "receives a Context Request from an MME for a UE that moved to EPS in idle mode") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfGivesAMappedContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the verification of the enclosed request is successful", true)], deed := "derives a mapped EPS NAS security context as in 8.6.1", done := true }
  broken := { roles := ["AMF"], facts := [("the verification of the enclosed request is successful", true)], deed := "derives a mapped EPS NAS security context as in 8.6.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfGivesAMappedContext.watch : Watch amfGivesAMappedContext where read := onOccasion "receives a Context Request from an MME for a UE that moved to EPS in idle mode" amfGivesAMappedContextCases

def wrongTauGetsNoContextCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the verification of the enclosed request is successful"], deeds := ["includes the mapped EPS NAS security context in the Context Response"] }]

/-- If it is wrong, the MME gets no mapped context. -/
abbrev wrongTauGetsNoContext : Rule (SecurityStep "receives a Context Request from an MME for a UE that moved to EPS in idle mode") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase wrongTauGetsNoContextCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the verification of the enclosed request is successful", false)], deed := "includes the mapped EPS NAS security context in the Context Response", done := false }
  broken := { roles := ["AMF"], facts := [("the verification of the enclosed request is successful", false)], deed := "includes the mapped EPS NAS security context in the Context Response", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongTauGetsNoContext.watch : Watch wrongTauGetsNoContext where read := onOccasion "receives a Context Request from an MME for a UE that moved to EPS in idle mode" wrongTauGetsNoContextCases

def fiveGParametersStayInsideCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["transfers 5G security parameters to an entity outside the 5G system"] }]

/-- Security parameters of 5G leave the 5G system in no case. -/
abbrev fiveGParametersStayInside : Rule (SecurityStep "receives a Context Request from an MME for a UE that moved to EPS in idle mode") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase fiveGParametersStayInsideCases
  demands x := x.done = false
  respected := { roles := ["AMF"], deed := "transfers 5G security parameters to an entity outside the 5G system", done := false }
  broken := { roles := ["AMF"], deed := "transfers 5G security parameters to an entity outside the 5G system", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fiveGParametersStayInside.watch : Watch fiveGParametersStayInside where read := onOccasion "receives a Context Request from an MME for a UE that moved to EPS in idle mode" fiveGParametersStayInsideCases

def mmeComparesTheAlgorithmsCases : List SecurityCase :=
  [{ who := ["MME"], deeds := ["compares the UE security algorithms to its configured list", "completes the procedure with a TAU Accept"] }]

/-- The MME compares the algorithms with its configured list, and ends the procedure with a TAU Accept. -/
abbrev mmeComparesTheAlgorithms : Rule (SecurityStep "receives the Context Response of an AMF with a mapped EPS security context") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeComparesTheAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["MME"], deed := "compares the UE security algorithms to its configured list", done := true }
  broken := { roles := ["MME"], deed := "compares the UE security algorithms to its configured list", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeComparesTheAlgorithms.watch : Watch mmeComparesTheAlgorithms where read := onOccasion "receives the Context Response of an AMF with a mapped EPS security context" mmeComparesTheAlgorithmsCases

def mmeChangesTheAlgorithmsCases : List SecurityCase :=
  [{ who := ["MME"], so := ["an algorithm change is required"], deeds := ["selects the NAS algorithm of highest priority in its configured list that is in the UE EPS security capabilities", "initiates a NAS SMC with the UE"] }]

/-- If others are needed, it selects the one that stands highest in its list among those that the UE supports, and has the UE change by a security mode procedure. -/
abbrev mmeChangesTheAlgorithms : Rule (SecurityStep "receives the Context Response of an AMF with a mapped EPS security context") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeChangesTheAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["MME"], facts := [("an algorithm change is required", true)], deed := "selects the NAS algorithm of highest priority in its configured list that is in the UE EPS security capabilities", done := true }
  broken := { roles := ["MME"], facts := [("an algorithm change is required", true)], deed := "selects the NAS algorithm of highest priority in its configured list that is in the UE EPS security capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeChangesTheAlgorithms.watch : Watch mmeChangesTheAlgorithms where read := onOccasion "receives the Context Response of an AMF with a mapped EPS security context" mmeChangesTheAlgorithmsCases

def mmeKeepsTheAlgorithmsCases : List SecurityCase :=
  [{ who := ["MME"], no := ["an algorithm change is required"], deeds := ["initiates a NAS SMC with the UE"] }]

/-- If not, this procedure is left out. -/
abbrev mmeKeepsTheAlgorithms : Rule (SecurityStep "receives the Context Response of an AMF with a mapped EPS security context") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeKeepsTheAlgorithmsCases
  demands x := x.done = false
  respected := { roles := ["MME"], facts := [("an algorithm change is required", false)], deed := "initiates a NAS SMC with the UE", done := false }
  broken := { roles := ["MME"], facts := [("an algorithm change is required", false)], deed := "initiates a NAS SMC with the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeKeepsTheAlgorithms.watch : Watch mmeKeepsTheAlgorithms where read := onOccasion "receives the Context Response of an AMF with a mapped EPS security context" mmeKeepsTheAlgorithmsCases

def newAlgorithmsBringNewKeysCases : List SecurityCase :=
  [{ who := ["MME", "UE"], deeds := ["derives new NAS keys with the new algorithms as in 7.2.8.1.2 of 33.401"] }]

/-- Both sides derive new NAS keys for the new algorithms, as in 33.401. -/
abbrev newAlgorithmsBringNewKeys : Rule (SecurityStep "performs a NAS SMC after an idle mode mobility from 5GS to EPS") where
  sources := [⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["MME", "UE"]
  applies x := x.inCase newAlgorithmsBringNewKeysCases
  demands x := x.done = true
  respected := { roles := ["MME"], deed := "derives new NAS keys with the new algorithms as in 7.2.8.1.2 of 33.401", done := true }
  broken := { roles := ["MME"], deed := "derives new NAS keys with the new algorithms as in 7.2.8.1.2 of 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAlgorithmsBringNewKeys.watch : Watch newAlgorithmsBringNewKeys where read := onOccasion "performs a NAS SMC after an idle mode mobility from 5GS to EPS" newAlgorithmsBringNewKeysCases

def mappedContextEndsInEpsCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["deletes any mapped 5G security context"] },
   { who := ["UE"], so := ["it has a full non-current native 5G NAS security context"], deeds := ["makes its full non-current native 5G NAS security context the current one"] }]

/-- After the handover or the TAU, the UE deletes a mapped 5G security context. A full native one that was not current then becomes the current one. -/
abbrev mappedContextEndsInEps : Rule (SecurityStep "has completed with success a move from 5GS to EPS over N26") where
  sources := [⟨"33.501", "8.3.2"⟩, ⟨"33.501", "8.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mappedContextEndsInEpsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "deletes any mapped 5G security context", done := true }
  broken := { roles := ["UE"], deed := "deletes any mapped 5G security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedContextEndsInEps.watch : Watch mappedContextEndsInEps where read := onOccasion "has completed with success a move from 5GS to EPS over N26" mappedContextEndsInEpsCases

/-! ## mapping of security contexts (33.501 8.6) -/

def epsKeyIsMappedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is an idle mode mobility"], deeds := ["derives KASME' from KAMF as in A.14 with the 5G uplink NAS COUNT of the TAU or Attach Request"] },
   { who := ["UE", "AMF"], so := ["it is a handover"], deeds := ["derives KASME' from KAMF as in A.14 with the 5G downlink NAS COUNT"] }]

/-- The mapped KASME comes from KAMF as in A.14: in idle mode with the uplink NAS COUNT of the request of the UE, in a handover with the downlink one. -/
abbrev epsKeyIsMapped : Rule (SecurityStep "maps a 5G security context to an EPS security context") where
  sources := [⟨"33.501", "8.6.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase epsKeyIsMappedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is an idle mode mobility", true)], deed := "derives KASME' from KAMF as in A.14 with the 5G uplink NAS COUNT of the TAU or Attach Request", done := true }
  broken := { roles := ["UE"], facts := [("it is an idle mode mobility", true)], deed := "derives KASME' from KAMF as in A.14 with the 5G uplink NAS COUNT of the TAU or Attach Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsKeyIsMapped.watch : Watch epsKeyIsMapped where read := onOccasion "maps a 5G security context to an EPS security context" epsKeyIsMappedCases

def epsContextIsMappedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["takes the value field of the eKSI from the ngKSI", "sets the type field of the eKSI to a mapped security context", "sets the EPS uplink and downlink NAS COUNTs to those of the current 5G security context", "sets the selected EPS NAS algorithms to those signalled to the UE in a NAS SMC"] }]

/-- The eKSI has the value of the ngKSI and the type of a mapped context. The two NAS COUNTs are those of the current 5G context. The EPS algorithms are those that the AMF told the UE in a security mode command. -/
abbrev epsContextIsMapped : Rule (SecurityStep "maps a 5G security context to an EPS security context") where
  sources := [⟨"33.501", "8.6.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase epsContextIsMappedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "takes the value field of the eKSI from the ngKSI", done := true }
  broken := { roles := ["UE"], deed := "takes the value field of the eKSI from the ngKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsContextIsMapped.watch : Watch epsContextIsMapped where read := onOccasion "maps a 5G security context to an EPS security context" epsContextIsMappedCases

def fiveGKeyIsMappedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is an idle mode mobility"], deeds := ["derives KAMF' from KASME as in A.15 with the EPS uplink NAS COUNT of the TAU message in the Registration Request"] },
   { who := ["UE", "AMF"], so := ["it is a handover"], deeds := ["derives KAMF' from KASME as in A.15 with the NH value"] }]

/-- The mapped KAMF comes from KASME as in A.15: in idle mode with the uplink EPS NAS COUNT of the enclosed TAU, in a handover with NH. -/
abbrev fiveGKeyIsMapped : Rule (SecurityStep "maps an EPS security context to a 5G security context") where
  sources := [⟨"33.501", "8.6.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase fiveGKeyIsMappedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is an idle mode mobility", true)], deed := "derives KAMF' from KASME as in A.15 with the EPS uplink NAS COUNT of the TAU message in the Registration Request", done := true }
  broken := { roles := ["UE"], facts := [("it is an idle mode mobility", true)], deed := "derives KAMF' from KASME as in A.15 with the EPS uplink NAS COUNT of the TAU message in the Registration Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fiveGKeyIsMapped.watch : Watch fiveGKeyIsMapped where read := onOccasion "maps an EPS security context to a 5G security context" fiveGKeyIsMappedCases

def fiveGContextIsMappedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["takes the value field of the ngKSI from the eKSI", "sets the type field of the ngKSI to a mapped security context", "sets the 5G NAS COUNTs to 0"] }]

/-- The ngKSI has the value of the eKSI and the type of a mapped context, and the 5G NAS COUNTs are zero. -/
abbrev fiveGContextIsMapped : Rule (SecurityStep "maps an EPS security context to a 5G security context") where
  sources := [⟨"33.501", "8.6.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase fiveGContextIsMappedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "takes the value field of the ngKSI from the eKSI", done := true }
  broken := { roles := ["UE"], deed := "takes the value field of the ngKSI from the eKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fiveGContextIsMapped.watch : Watch fiveGContextIsMapped where read := onOccasion "maps an EPS security context to a 5G security context" fiveGContextIsMappedCases

end FiveG.Security
