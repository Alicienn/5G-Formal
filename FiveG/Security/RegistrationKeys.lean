import FiveG.Security.Packets

/-! The keys when a registration changes the AMF (33.501 6.9.3 and 6.9.6), and the rules on security procedures that run at the same time (6.9.5).
"The flag" is K_AMF_change_flag. The `old` AMF is the source AMF of 6.9.3, which holds the context, the `new` one the target AMF.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## context transfer in a mobility registration update (33.501 6.9.3) -/

def newAmfAsksForTheContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the source AMF a context transfer request", "gives it the 5G-GUTI", "gives it the Access Type", "gives it the received Registration Request message"] }]

/-- The new AMF asks the old one for the context. Its message holds the 5G-GUTI, the access type and the REGISTRATION REQUEST as it was received. -/
abbrev newAmfAsksForTheContext : Rule (SecurityStep "receives a REGISTRATION REQUEST for mobility with the 5G-GUTI that another AMF gave") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newAmfAsksForTheContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the source AMF a context transfer request", done := true }
  broken := { roles := ["AMF"], deed := "sends the source AMF a context transfer request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfAsksForTheContext.watch : Watch newAmfAsksForTheContext where read := onProtectedOccasion "receives a REGISTRATION REQUEST for mobility with the 5G-GUTI that another AMF gave" newAmfAsksForTheContextCases

def oldAmfChecksTheRequestCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["searches the data of the UE"] },
   { who := ["AMF"], so := ["the UE is found"], deeds := ["checks the integrity of the Registration Request with the 5G NAS security context of the Access Type", "determines by its local policy whether to derive KAMF horizontally"] }]

/-- The old AMF looks for the UE, and checks the integrity of the REGISTRATION REQUEST with the NAS security context of the access type. Its local policy decides whether it derives a new KAMF horizontally. -/
abbrev oldAmfChecksTheRequest : Rule (SecurityStep "receives a context transfer request for a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oldAmfChecksTheRequestCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "searches the data of the UE", done := true }
  broken := { roles := ["AMF"], deed := "searches the data of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldAmfChecksTheRequest.watch : Watch oldAmfChecksTheRequest where read := onProtectedOccasion "receives a context transfer request for a mobility registration update" oldAmfChecksTheRequestCases

def oldAmfAnswersWithTheSupiCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE is found", "the integrity check succeeds"], deeds := ["gives the SUPI"] },
   { who := ["AMF"], so := ["the UE is found", "the integrity check succeeds"], no := ["it changes KAMF by a horizontal derivation"], deeds := ["gives the current 5G security context"] }]

/-- If the UE is found and the check succeeds, the answer holds the SUPI. If KAMF stays, the current security context goes with it. -/
abbrev oldAmfAnswersWithTheSupi : Rule (SecurityStep "receives a context transfer request for a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oldAmfAnswersWithTheSupiCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is found", true), ("the integrity check succeeds", true)], deed := "gives the SUPI", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is found", true), ("the integrity check succeeds", true)], deed := "gives the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldAmfAnswersWithTheSupi.watch : Watch oldAmfAnswersWithTheSupi where read := onProtectedOccasion "receives a context transfer request for a mobility registration update" oldAmfAnswersWithTheSupiCases

def oldAmfDerivesANewKeyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE is found", "the integrity check succeeds", "it changes KAMF by a horizontal derivation"], deeds := ["derives the new KAMF from the active KAMF and the uplink NAS COUNT of the Registration Request as in A.13", "gives the new KAMF an ngKSI with the value and the type of the current one", "gives the new KAMF", "gives the new ngKSI", "gives the UE security capability", "gives keyAmfHDerivationInd", "deletes the stored non-current 5G security contexts"] }]

/-- If the old AMF derives a new KAMF, it does so as A.13 says, from the active KAMF and the uplink NAS COUNT of the REGISTRATION REQUEST. The ngKSI of the new key takes its value and its type from that of the old one. The answer holds the new KAMF, its ngKSI, the UE security capability and keyAmfHDerivationInd. The old AMF deletes the contexts that are not current. -/
abbrev oldAmfDerivesANewKey : Rule (SecurityStep "receives a context transfer request for a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oldAmfDerivesANewKeyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is found", true), ("the integrity check succeeds", true), ("it changes KAMF by a horizontal derivation", true)], deed := "derives the new KAMF from the active KAMF and the uplink NAS COUNT of the Registration Request as in A.13", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is found", true), ("the integrity check succeeds", true), ("it changes KAMF by a horizontal derivation", true)], deed := "derives the new KAMF from the active KAMF and the uplink NAS COUNT of the Registration Request as in A.13", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldAmfDerivesANewKey.watch : Watch oldAmfDerivesANewKey where read := onProtectedOccasion "receives a context transfer request for a mobility registration update" oldAmfDerivesANewKeyCases

def oldAmfMayGiveTheContextCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE is found", "the integrity check succeeds"], no := ["it changes KAMF by a horizontal derivation"], deeds := ["gives the current 5G security context"] },
   { who := ["AMF"], so := ["the UE is found", "the integrity check succeeds", "it changes KAMF by a horizontal derivation"], deeds := ["gives the new KAMF"] }]

/-- The steps of the clause put the transfer of a context as an option: the current one if KAMF stays, a new one derived from it if KAMF changes. -/
abbrev oldAmfMayGiveTheContext : Rule (SecurityStep "receives a context transfer request for a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase oldAmfMayGiveTheContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is found", true), ("the integrity check succeeds", true), ("it changes KAMF by a horizontal derivation", false)], deed := "gives the current 5G security context", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is found", true), ("the integrity check succeeds", true), ("it changes KAMF by a horizontal derivation", false)], deed := "gives the current 5G security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldAmfMayGiveTheContext.watch : Watch oldAmfMayGiveTheContext where read := onProtectedOccasion "receives a context transfer request for a mobility registration update" oldAmfMayGiveTheContextCases

def oldKeyStaysBehindCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it changes KAMF by a horizontal derivation"], deeds := ["gives the old KAMF", "gives a non-current 5G security context"] },
   { who := ["AMF"], no := ["it changes KAMF by a horizontal derivation"], deeds := ["gives keyAmfHDerivationInd"] }]

/-- Once it has derived a new KAMF, the old AMF gives neither the old KAMF nor a context that is not current. Without a horizontal derivation there is no keyAmfHDerivationInd. -/
abbrev oldKeyStaysBehind : Rule (SecurityStep "receives a context transfer request for a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oldKeyStaysBehindCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it changes KAMF by a horizontal derivation", true)], deed := "gives the old KAMF", done := false }
  broken := { roles := ["AMF"], facts := [("it changes KAMF by a horizontal derivation", true)], deed := "gives the old KAMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldKeyStaysBehind.watch : Watch oldKeyStaysBehind where read := onProtectedOccasion "receives a context transfer request for a mobility registration update" oldKeyStaysBehindCases

def unknownUeIsReportedCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the UE is found"], deeds := ["indicates that the 5G-GUTI cannot be retrieved"] },
   { who := ["AMF"], so := ["the UE is found"], no := ["the integrity check succeeds"], deeds := ["indicates that the 5G-GUTI cannot be retrieved"] }]

/-- If the UE is not found or the check fails, the answer says that the 5G-GUTI cannot be retrieved. -/
abbrev unknownUeIsReported : Rule (SecurityStep "receives a context transfer request for a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unknownUeIsReportedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is found", false)], deed := "indicates that the 5G-GUTI cannot be retrieved", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is found", false)], deed := "indicates that the 5G-GUTI cannot be retrieved", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownUeIsReported.watch : Watch unknownUeIsReported where read := onProtectedOccasion "receives a context transfer request for a mobility registration update" unknownUeIsReportedCases

def unknownUeGetsNothingCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the UE is found"], deeds := ["gives the SUPI", "gives the current 5G security context", "gives the new KAMF"] },
   { who := ["AMF"], so := ["the UE is found"], no := ["the integrity check succeeds"], deeds := ["gives the SUPI", "gives the current 5G security context", "gives the new KAMF"] }]

/-- It then holds neither the SUPI nor a security context. -/
abbrev unknownUeGetsNothing : Rule (SecurityStep "receives a context transfer request for a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unknownUeGetsNothingCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the UE is found", false)], deed := "gives the SUPI", done := false }
  broken := { roles := ["AMF"], facts := [("the UE is found", false)], deed := "gives the SUPI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownUeGetsNothing.watch : Watch unknownUeGetsNothing where read := onProtectedOccasion "receives a context transfer request for a mobility registration update" unknownUeGetsNothingCases

def oldAmfDeletesTheContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["deletes the 5G security context that it holds"] }]

/-- The old AMF deletes the security context that it holds. -/
abbrev oldAmfDeletesTheContext : Rule (SecurityStep "has transferred the context of a UE in a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oldAmfDeletesTheContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "deletes the 5G security context that it holds", done := true }
  broken := { roles := ["AMF"], deed := "deletes the 5G security context that it holds", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldAmfDeletesTheContext.watch : Watch oldAmfDeletesTheContext where read := onProtectedOccasion "has transferred the context of a UE in a mobility registration update" oldAmfDeletesTheContextCases

def newAmfTakesTheAnswerCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the answer has a SUPI"], deeds := ["creates an entry for the UE"] },
   { who := ["AMF"], so := ["the answer has a SUPI", "the answer has a 5G security context"], deeds := ["stores the received 5G security context"] },
   { who := ["AMF"], so := ["the answer says that the UE could not be identified"], deeds := ["initiates the subscription identification procedure of 6.12.4"] },
   { who := ["AMF"], so := ["the answer has keyAmfHDerivationInd"], deeds := ["decides by its local policy whether to use the received KAMF"] }]

/-- With a SUPI in the answer, the new AMF makes an entry for the UE and stores the context received. If the UE could not be identified, it starts the identification of the subscriber of 6.12.4. With keyAmfHDerivationInd, its local policy decides whether it uses the new KAMF. -/
abbrev newAmfTakesTheAnswer : Rule (SecurityStep "receives the answer of the source AMF in a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newAmfTakesTheAnswerCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the answer has a SUPI", true)], deed := "creates an entry for the UE", done := true }
  broken := { roles := ["AMF"], facts := [("the answer has a SUPI", true)], deed := "creates an entry for the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfTakesTheAnswer.watch : Watch newAmfTakesTheAnswer where read := onProtectedOccasion "receives the answer of the source AMF in a mobility registration update" newAmfTakesTheAnswerCases

def newAmfMayAuthenticateCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the answer has keyAmfHDerivationInd"], no := ["it decides to use the received KAMF"], deeds := ["performs a re-authentication of the UE"] }]

/-- If it decides against this KAMF, it can authenticate the UE again, to have a new NAS security context. -/
abbrev newAmfMayAuthenticate : Rule (SecurityStep "receives the answer of the source AMF in a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase newAmfMayAuthenticateCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the answer has keyAmfHDerivationInd", true), ("it decides to use the received KAMF", false)], deed := "performs a re-authentication of the UE", done := true }
  broken := { roles := ["AMF"], facts := [("the answer has keyAmfHDerivationInd", true), ("it decides to use the received KAMF", false)], deed := "performs a re-authentication of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfMayAuthenticate.watch : Watch newAmfMayAuthenticate where read := onProtectedOccasion "receives the answer of the source AMF in a mobility registration update" newAmfMayAuthenticateCases

def newAmfUsesTheDerivedKeyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the answer has keyAmfHDerivationInd", "it decides to use the received KAMF"], deeds := ["resets the NAS COUNTs to zero", "derives new KNASint and KNASenc from the new KAMF with the selected algorithms", "sends a NAS SECURITY MODE COMMAND with the K_AMF_change_flag set to 1", "includes the replayed UE security capabilities, the selected NAS algorithms and the ngKSI of the new KAMF", "protects the integrity of the command with the new KNASint"] }]

/-- If it decides for it, it sets the NAS COUNTs to zero and derives new NAS keys from it with the algorithms selected. It sends the UE a NAS SECURITY MODE COMMAND with the flag at 1, the UE security capabilities, the algorithms selected and the ngKSI of the new KAMF, its integrity protected with the new KNASint. -/
abbrev newAmfUsesTheDerivedKey : Rule (SecurityStep "receives the answer of the source AMF in a mobility registration update") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newAmfUsesTheDerivedKeyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the answer has keyAmfHDerivationInd", true), ("it decides to use the received KAMF", true)], deed := "resets the NAS COUNTs to zero", done := true }
  broken := { roles := ["AMF"], facts := [("the answer has keyAmfHDerivationInd", true), ("it decides to use the received KAMF", true)], deed := "resets the NAS COUNTs to zero", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfUsesTheDerivedKey.watch : Watch newAmfUsesTheDerivedKey where read := onProtectedOccasion "receives the answer of the source AMF in a mobility registration update" newAmfUsesTheDerivedKeyCases

def ueFollowsTheDerivedKeyCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives the new KAMF from the KAMF of the received ngKSI with the uplink NAS COUNT of its initial NAS message", "derives new KNASint and KNASenc from the new KAMF", "resets the NAS COUNTs to zero"] },
   { who := ["UE"], so := ["it is a mobility registration update"], deeds := ["gives the new KAMF the received ngKSI", "checks the integrity of the command with the new KNASint"] }]

/-- The UE derives the new KAMF from the KAMF that the ngKSI names and the uplink NAS COUNT of its initial NAS message, and gives it this ngKSI. It derives new NAS keys from it, checks the command with the new KNASint, and sets its NAS COUNTs to zero. -/
abbrev ueFollowsTheDerivedKey : Rule (SecurityStep "receives a NAS SECURITY MODE COMMAND with the K_AMF_change_flag set to 1") where
  sources := [⟨"33.501", "6.9.3"⟩, ⟨"33.501", "6.9.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueFollowsTheDerivedKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives the new KAMF from the KAMF of the received ngKSI with the uplink NAS COUNT of its initial NAS message", done := true }
  broken := { roles := ["UE"], deed := "derives the new KAMF from the KAMF of the received ngKSI with the uplink NAS COUNT of its initial NAS message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueFollowsTheDerivedKey.watch : Watch ueFollowsTheDerivedKey where read := onProtectedOccasion "receives a NAS SECURITY MODE COMMAND with the K_AMF_change_flag set to 1" ueFollowsTheDerivedKeyCases

def ueDerivesItsKgnbAgainCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is a mobility registration update"], deeds := ["derives a new initial KgNB from the new KAMF as in A.9", "associates the new initial KgNB with the NCC value 0"] }]

/-- In a mobility registration update, the UE then derives a new initial KgNB from the new KAMF as A.9 says, and ties it to an NCC of zero. -/
abbrev ueDerivesItsKgnbAgain : Rule (SecurityStep "receives a NAS SECURITY MODE COMMAND with the K_AMF_change_flag set to 1") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDerivesItsKgnbAgainCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is a mobility registration update", true)], deed := "derives a new initial KgNB from the new KAMF as in A.9", done := true }
  broken := { roles := ["UE"], facts := [("it is a mobility registration update", true)], deed := "derives a new initial KgNB from the new KAMF as in A.9", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDerivesItsKgnbAgain.watch : Watch ueDerivesItsKgnbAgain where read := onProtectedOccasion "receives a NAS SECURITY MODE COMMAND with the K_AMF_change_flag set to 1" ueDerivesItsKgnbAgainCases

def newKeyIsStoredAtTheEndCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the registration is successful"], deeds := ["replaces the stored KAMF and ngKSI on both the USIM and the ME with the new ones"] }]

/-- Once the registration has succeeded, the ME puts the new KAMF and its ngKSI in the place of those stored on the USIM and in the ME. -/
abbrev newKeyIsStoredAtTheEnd : Rule (SecurityStep "ends a mobility registration update in which KAMF changed") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase newKeyIsStoredAtTheEndCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the registration is successful", true)], deed := "replaces the stored KAMF and ngKSI on both the USIM and the ME with the new ones", done := true }
  broken := { roles := ["ME"], facts := [("the registration is successful", true)], deed := "replaces the stored KAMF and ngKSI on both the USIM and the ME with the new ones", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newKeyIsStoredAtTheEnd.watch : Watch newKeyIsStoredAtTheEnd where read := onProtectedOccasion "ends a mobility registration update in which KAMF changed" newKeyIsStoredAtTheEndCases

def oldKeyStaysUntilTheEndCases : List SecurityCase :=
  [{ who := ["ME"], no := ["the registration is successful"], deeds := ["replaces the stored KAMF and ngKSI on both the USIM and the ME with the new ones"] }]

/-- If it has not succeeded, those stored are not replaced. -/
abbrev oldKeyStaysUntilTheEnd : Rule (SecurityStep "ends a mobility registration update in which KAMF changed") where
  sources := [⟨"33.501", "6.9.3"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase oldKeyStaysUntilTheEndCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("the registration is successful", false)], deed := "replaces the stored KAMF and ngKSI on both the USIM and the ME with the new ones", done := false }
  broken := { roles := ["ME"], facts := [("the registration is successful", false)], deed := "replaces the stored KAMF and ngKSI on both the USIM and the ME with the new ones", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldKeyStaysUntilTheEnd.watch : Watch oldKeyStaysUntilTheEnd where read := onProtectedOccasion "ends a mobility registration update in which KAMF changed" oldKeyStaysUntilTheEndCases

/-! ## security procedures at the same time (33.501 6.9.5) -/

def newKeyWaitsForTheCommandCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["a NAS SMC procedure is ongoing with the UE"], deeds := ["starts the N2 procedure"] }]

/-- The AMF starts no N2 procedure with a new key for a UE while a NAS security mode command procedure is under way with this UE. -/
abbrev newKeyWaitsForTheCommand : Rule (SecurityStep "is about to start an N2 procedure that includes a new key") where
  sources := [⟨"33.501", "6.9.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newKeyWaitsForTheCommandCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("a NAS SMC procedure is ongoing with the UE", true)], deed := "starts the N2 procedure", done := false }
  broken := { roles := ["AMF"], facts := [("a NAS SMC procedure is ongoing with the UE", true)], deed := "starts the N2 procedure", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newKeyWaitsForTheCommand.watch : Watch newKeyWaitsForTheCommand where read := onProtectedOccasion "is about to start an N2 procedure that includes a new key" newKeyWaitsForTheCommandCases

def commandWaitsForOtherProceduresCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["an N2 procedure that includes a new key is ongoing with the UE"], deeds := ["starts the NAS SMC procedure"] },
   { who := ["AMF"], so := ["a primary authentication or a NAS SMC procedure is ongoing on a parallel NAS connection"], deeds := ["starts the NAS SMC procedure"] }]

/-- The AMF starts no NAS security mode command procedure while an N2 procedure with a new key is under way with the UE, nor while a primary authentication or another such procedure is under way on the parallel NAS connection. -/
abbrev commandWaitsForOtherProcedures : Rule (SecurityStep "is about to start a NAS SMC procedure") where
  sources := [⟨"33.501", "6.9.5.1"⟩, ⟨"33.501", "6.9.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase commandWaitsForOtherProceduresCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("an N2 procedure that includes a new key is ongoing with the UE", true)], deed := "starts the NAS SMC procedure", done := false }
  broken := { roles := ["AMF"], facts := [("an N2 procedure that includes a new key is ongoing with the UE", true)], deed := "starts the NAS SMC procedure", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandWaitsForOtherProcedures.watch : Watch commandWaitsForOtherProcedures where read := onProtectedOccasion "is about to start a NAS SMC procedure" commandWaitsForOtherProceduresCases

def authenticationWaitsForTheOtherConnectionCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["a primary authentication or a NAS SMC procedure is ongoing on a parallel NAS connection"], deeds := ["starts the primary authentication"] }]

/-- The SEAF starts no primary authentication either while one of these two is under way on the parallel NAS connection. -/
abbrev authenticationWaitsForTheOtherConnection : Rule (SecurityStep "is about to start a primary authentication") where
  sources := [⟨"33.501", "6.9.5.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase authenticationWaitsForTheOtherConnectionCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("a primary authentication or a NAS SMC procedure is ongoing on a parallel NAS connection", true)], deed := "starts the primary authentication", done := false }
  broken := { roles := ["SEAF"], facts := [("a primary authentication or a NAS SMC procedure is ongoing on a parallel NAS connection", true)], deed := "starts the primary authentication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationWaitsForTheOtherConnection.watch : Watch authenticationWaitsForTheOtherConnection where read := onProtectedOccasion "is about to start a primary authentication" authenticationWaitsForTheOtherConnectionCases

def newContextsComeOneAtATimeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["performs the authentication and the NAS SMC procedure on one NAS signalling connection at a time"] }]

/-- An authentication and the NAS security mode command procedure that follows it are done on one NAS connection at a time. -/
abbrev newContextsComeOneAtATime : Rule (SecurityStep "takes a new 5G security context into use for a UE with two NAS connections") where
  sources := [⟨"33.501", "6.9.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newContextsComeOneAtATimeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "performs the authentication and the NAS SMC procedure on one NAS signalling connection at a time", done := true }
  broken := { roles := ["AMF"], deed := "performs the authentication and the NAS SMC procedure on one NAS signalling connection at a time", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newContextsComeOneAtATime.watch : Watch newContextsComeOneAtATime where read := onProtectedOccasion "takes a new 5G security context into use for a UE with two NAS connections" newContextsComeOneAtATimeCases

def handoverWaitsForSecurityCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the handover is to another AMF", "it sent a NAS SECURITY MODE COMMAND for a new KAMF and the NAS SMC procedure is not completed"], deeds := ["initiates the handover"] },
   { who := ["AMF"], so := ["the handover is to another RAT", "it sent a NAS SECURITY MODE COMMAND for a new KAMF and the NAS SMC procedure is not completed"], deeds := ["initiates the handover"] },
   { who := ["AMF"], so := ["the handover is to another AMF", "it started a UE Context Modification for a new KgNB and this procedure is not completed"], no := ["it decides to change KAMF for the handover"], deeds := ["initiates the handover"] }]

/-- An AMF that is taking a new KAMF into use waits for the end of the NAS security mode command procedure before it starts a handover to another AMF or another RAT. One that is taking a new KgNB into use by a UE context modification, and does not change KAMF for the handover, waits for the end of this modification, successful or not, before a handover to another AMF. -/
abbrev handoverWaitsForSecurity : Rule (SecurityStep "is asked by the serving node for a handover") where
  sources := [⟨"33.501", "6.9.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handoverWaitsForSecurityCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the handover is to another AMF", true), ("it sent a NAS SECURITY MODE COMMAND for a new KAMF and the NAS SMC procedure is not completed", true)], deed := "initiates the handover", done := false }
  broken := { roles := ["AMF"], facts := [("the handover is to another AMF", true), ("it sent a NAS SECURITY MODE COMMAND for a new KAMF and the NAS SMC procedure is not completed", true)], deed := "initiates the handover", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverWaitsForSecurity.watch : Watch handoverWaitsForSecurity where read := onProtectedOccasion "is asked by the serving node for a handover" handoverWaitsForSecurityCases

def sourceAmfFallsSilentCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it knows that the handover has failed", "it knows that the handover has been cancelled"], deeds := ["sends a downlink NAS message to the UE"] }]

/-- From then on the source AMF sends the UE no downlink NAS message, until it knows that the handover has failed or was cancelled. -/
abbrev sourceAmfFallsSilent : Rule (SecurityStep "has started a handover to another AMF or to an MME") where
  sources := [⟨"33.501", "6.9.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sourceAmfFallsSilentCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it knows that the handover has failed", false), ("it knows that the handover has been cancelled", false)], deed := "sends a downlink NAS message to the UE", done := false }
  broken := { roles := ["AMF"], facts := [("it knows that the handover has failed", false), ("it knows that the handover has been cancelled", false)], deed := "sends a downlink NAS message to the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceAmfFallsSilent.watch : Watch sourceAmfFallsSilent where read := onProtectedOccasion "has started a handover to another AMF or to an MME" sourceAmfFallsSilentCases

def transferWaitsForTheCommandCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it sent a NAS SECURITY MODE COMMAND for a new KAMF and the NAS SMC procedure is not completed"], deeds := ["transfers the context"] }]

/-- An AMF that is taking a new KAMF into use waits for the end of the NAS security mode command procedure before it gives the context. -/
abbrev transferWaitsForTheCommand : Rule (SecurityStep "is asked by another AMF for the context of a UE") where
  sources := [⟨"33.501", "6.9.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase transferWaitsForTheCommandCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it sent a NAS SECURITY MODE COMMAND for a new KAMF and the NAS SMC procedure is not completed", true)], deed := "transfers the context", done := false }
  broken := { roles := ["AMF"], facts := [("it sent a NAS SECURITY MODE COMMAND for a new KAMF and the NAS SMC procedure is not completed", true)], deed := "transfers the context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferWaitsForTheCommand.watch : Watch transferWaitsForTheCommand where read := onProtectedOccasion "is asked by another AMF for the context of a UE" transferWaitsForTheCommandCases

def secondRegistrationWaitsCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the primary authentication on the first NAS connection is complete"], deeds := ["initiates the registration"] }]

/-- The UE does not start this registration before the primary authentication on the first connection is complete. -/
abbrev secondRegistrationWaits : Rule (SecurityStep "is about to register over a second NAS connection with an AMF of the same network") where
  sources := [⟨"33.501", "6.9.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase secondRegistrationWaitsCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the primary authentication on the first NAS connection is complete", false)], deed := "initiates the registration", done := false }
  broken := { roles := ["UE"], facts := [("the primary authentication on the first NAS connection is complete", false)], deed := "initiates the registration", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondRegistrationWaits.watch : Watch secondRegistrationWaits where read := onProtectedOccasion "is about to register over a second NAS connection with an AMF of the same network" secondRegistrationWaitsCases

/-! ## AMF reallocation by direct NAS reroute (33.501 6.9.6) -/

def initialAmfGivesTheClearRequestCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the complete Registration Request in clear text", "determines by its local policy whether to derive KAMF horizontally"] },
   { who := ["AMF"], no := ["it changes KAMF by a horizontal derivation"], deeds := ["sends the current security context"] },
   { who := ["AMF"], so := ["it changes KAMF by a horizontal derivation"], deeds := ["derives a new security context", "sends the derived security context", "sends keyAmfHDerivationInd"] }]

/-- The initial AMF gives the target AMF the complete REGISTRATION REQUEST in clear. Its local policy decides whether it derives a new KAMF horizontally. If not, it gives the current security context; if so, the context derived and keyAmfHDerivationInd. -/
abbrev initialAmfGivesTheClearRequest : Rule (SecurityStep "hands a registration over to another AMF by direct NAS reroute") where
  sources := [⟨"33.501", "6.9.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase initialAmfGivesTheClearRequestCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the complete Registration Request in clear text", done := true }
  broken := { roles := ["AMF"], deed := "sends the complete Registration Request in clear text", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialAmfGivesTheClearRequest.watch : Watch initialAmfGivesTheClearRequest where read := onProtectedOccasion "hands a registration over to another AMF by direct NAS reroute" initialAmfGivesTheClearRequestCases

def initialAmfDoesNotMixTheContextsCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it changes KAMF by a horizontal derivation"], deeds := ["sends the current security context"] },
   { who := ["AMF"], no := ["it changes KAMF by a horizontal derivation"], deeds := ["sends keyAmfHDerivationInd"] }]

/-- It does not give the current context after a derivation, nor the indication without one. -/
abbrev initialAmfDoesNotMixTheContexts : Rule (SecurityStep "hands a registration over to another AMF by direct NAS reroute") where
  sources := [⟨"33.501", "6.9.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase initialAmfDoesNotMixTheContextsCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it changes KAMF by a horizontal derivation", true)], deed := "sends the current security context", done := false }
  broken := { roles := ["AMF"], facts := [("it changes KAMF by a horizontal derivation", true)], deed := "sends the current security context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialAmfDoesNotMixTheContexts.watch : Watch initialAmfDoesNotMixTheContexts where read := onProtectedOccasion "hands a registration over to another AMF by direct NAS reroute" initialAmfDoesNotMixTheContextsCases

def rerouteTargetUsesTheContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["decides by its local policy whether to authenticate the UE"] },
   { who := ["AMF"], so := ["it received keyAmfHDerivationInd"], deeds := ["initiates a NAS SMC procedure"] },
   { who := ["AMF"], no := ["it received keyAmfHDerivationInd"], deeds := ["uses the received security context", "protects its NAS messages, the authentication request included, with the received security context"] }]

/-- The target AMF decides by its local policy whether to authenticate the UE. With keyAmfHDerivationInd, it starts a NAS security mode command procedure. Without it, it uses the context received and protects its NAS messages with it, an AUTHENTICATION REQUEST included. -/
abbrev rerouteTargetUsesTheContext : Rule (SecurityStep "takes over a registration by direct NAS reroute") where
  sources := [⟨"33.501", "6.9.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rerouteTargetUsesTheContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "decides by its local policy whether to authenticate the UE", done := true }
  broken := { roles := ["AMF"], deed := "decides by its local policy whether to authenticate the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rerouteTargetUsesTheContext.watch : Watch rerouteTargetUsesTheContext where read := onProtectedOccasion "takes over a registration by direct NAS reroute" rerouteTargetUsesTheContextCases

end FiveG.Security
