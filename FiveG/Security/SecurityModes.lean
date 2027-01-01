import FiveG.Security.Packets

/-! The NAS security mode command procedure (33.501 6.7.2) and the AS security mode command procedure (6.7.4).
"The flag" is K_AMF_change_flag, which tells the UE to derive a new KAMF from the present one. "Horizontally" means from the present KAMF, as in A.13.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## the NAS security mode command procedure (33.501 6.7.2) -/

def nasSecurityComesWithTheProcedureCases : List SecurityCase :=
  [{ who := ["AMF", "UE"], deeds := ["does so by the NAS SMC procedure"] }]

/-- This procedure is what establishes it. -/
abbrev nasSecurityComesWithTheProcedure : Rule (SecurityStep "establishes the NAS security context between the UE and the AMF") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["AMF", "UE"]
  applies x := x.inCase nasSecurityComesWithTheProcedureCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "does so by the NAS SMC procedure", done := true }
  broken := { roles := ["AMF"], deed := "does so by the NAS SMC procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasSecurityComesWithTheProcedure.watch : Watch nasSecurityComesWithTheProcedure where read := onProtectedOccasion "establishes the NAS security context between the UE and the AMF" nasSecurityComesWithTheProcedureCases

def amfActivatesInOrderCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["activates NAS integrity protection before it sends the command", "activates NAS uplink deciphering after it has sent the command"] },
   { who := ["AMF"], so := ["the NAS SECURITY MODE COMPLETE has been received"], deeds := ["starts NAS downlink ciphering with this context"] }]

/-- The AMF activates integrity protection before it sends the NAS SECURITY MODE COMMAND, uplink deciphering after it has sent it, and downlink ciphering once it has received the NAS SECURITY MODE COMPLETE. -/
abbrev amfActivatesInOrder : Rule (SecurityStep "runs a NAS SMC procedure with a UE") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfActivatesInOrderCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "activates NAS integrity protection before it sends the command", done := true }
  broken := { roles := ["AMF"], deed := "activates NAS integrity protection before it sends the command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfActivatesInOrder.watch : Watch amfActivatesInOrder where read := onProtectedOccasion "runs a NAS SMC procedure with a UE" amfActivatesInOrderCases

def amfDoesNotCipherTooEarlyCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the NAS SECURITY MODE COMPLETE has been received"], deeds := ["starts NAS downlink ciphering with this context"] }]

/-- Before this answer, no downlink message is ciphered with this context. -/
abbrev amfDoesNotCipherTooEarly : Rule (SecurityStep "runs a NAS SMC procedure with a UE") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfDoesNotCipherTooEarlyCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the NAS SECURITY MODE COMPLETE has been received", false)], deed := "starts NAS downlink ciphering with this context", done := false }
  broken := { roles := ["AMF"], facts := [("the NAS SECURITY MODE COMPLETE has been received", false)], deed := "starts NAS downlink ciphering with this context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDoesNotCipherTooEarly.watch : Watch amfDoesNotCipherTooEarly where read := onProtectedOccasion "runs a NAS SMC procedure with a UE" amfDoesNotCipherTooEarlyCases

def commandIsCompleteCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["gives the replayed UE security capabilities", "gives the selected NAS algorithms", "gives the ngKSI", "protects the integrity of the command", "protects it with the NAS integrity key of the KAMF that the ngKSI names"] }]

/-- The command gives back the UE security capabilities, and holds the NAS algorithms selected and the ngKSI that names KAMF. Its integrity is protected with the key that comes from this KAMF. -/
abbrev commandIsComplete : Rule (SecurityStep "sends a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase commandIsCompleteCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "gives the replayed UE security capabilities", done := true }
  broken := { roles := ["AMF"], deed := "gives the replayed UE security capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandIsComplete.watch : Watch commandIsComplete where read := onProtectedOccasion "sends a NAS SECURITY MODE COMMAND" commandIsCompleteCases

def commandIsNotCipheredCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["ciphers the command"] }]

/-- The command is not ciphered. -/
abbrev commandIsNotCiphered : Rule (SecurityStep "sends a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase commandIsNotCipheredCases
  demands x := x.done = false
  respected := { roles := ["AMF"], deed := "ciphers the command", done := false }
  broken := { roles := ["AMF"], deed := "ciphers the command", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandIsNotCiphered.watch : Watch commandIsNotCiphered where read := onProtectedOccasion "sends a NAS SECURITY MODE COMMAND" commandIsNotCipheredCases

def commandMayHoldMoreCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["a new KAMF is calculated from the present one"], deeds := ["gives the K_AMF_change_flag"] },
   { who := ["AMF"], deeds := ["asks for the complete initial NAS message", "gives the ABBA parameter"] }]

/-- It may hold the flag, which tells that a new KAMF is calculated, a request for the complete initial NAS message, and the ABBA parameter. -/
abbrev commandMayHoldMore : Rule (SecurityStep "sends a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase commandMayHoldMoreCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("a new KAMF is calculated from the present one", true)], deed := "gives the K_AMF_change_flag", done := true }
  broken := { roles := ["AMF"], facts := [("a new KAMF is calculated from the present one", true)], deed := "gives the K_AMF_change_flag", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandMayHoldMore.watch : Watch commandMayHoldMore where read := onProtectedOccasion "sends a NAS SECURITY MODE COMMAND" commandMayHoldMoreCases

def flagTellsTheNewKeyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["KAMF is derived horizontally in a mobility registration update"], deeds := ["gives the K_AMF_change_flag"] },
   { who := ["AMF"], so := ["KAMF is derived horizontally in a multiple registration in the same PLMN"], deeds := ["gives the K_AMF_change_flag"] }]

/-- The flag is there when KAMF was derived horizontally in a mobility registration update, or in a second registration in the same PLMN. -/
abbrev flagTellsTheNewKey : Rule (SecurityStep "sends a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase flagTellsTheNewKeyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("KAMF is derived horizontally in a mobility registration update", true)], deed := "gives the K_AMF_change_flag", done := true }
  broken := { roles := ["AMF"], facts := [("KAMF is derived horizontally in a mobility registration update", true)], deed := "gives the K_AMF_change_flag", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagTellsTheNewKey.watch : Watch flagTellsTheNewKey where read := onProtectedOccasion "sends a NAS SECURITY MODE COMMAND" flagTellsTheNewKeyCases

def flagNeedsANewKeyCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["a new KAMF is calculated from the present one", "KAMF is derived horizontally in a mobility registration update", "KAMF is derived horizontally in a multiple registration in the same PLMN"], deeds := ["gives the K_AMF_change_flag"] }]

/-- Without a new KAMF calculated so, the flag is not given. -/
abbrev flagNeedsANewKey : Rule (SecurityStep "sends a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase flagNeedsANewKeyCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("a new KAMF is calculated from the present one", false), ("KAMF is derived horizontally in a mobility registration update", false), ("KAMF is derived horizontally in a multiple registration in the same PLMN", false)], deed := "gives the K_AMF_change_flag", done := false }
  broken := { roles := ["AMF"], facts := [("a new KAMF is calculated from the present one", false), ("KAMF is derived horizontally in a mobility registration update", false), ("KAMF is derived horizontally in a multiple registration in the same PLMN", false)], deed := "gives the K_AMF_change_flag", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagNeedsANewKey.watch : Watch flagNeedsANewKey where read := onProtectedOccasion "sends a NAS SECURITY MODE COMMAND" flagNeedsANewKeyCases

def epsAlgorithmsAreGivenCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the network supports interworking with the N26 interface"], deeds := ["gives the selected EPS NAS algorithms", "stores the selected EPS NAS algorithms in the UE security context"] }]

/-- In a network that interworks over N26, the command also holds the NAS algorithms selected for EPS, for use after a move there, and the AMF stores them in the security context of the UE. -/
abbrev epsAlgorithmsAreGiven : Rule (SecurityStep "sends a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase epsAlgorithmsAreGivenCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the network supports interworking with the N26 interface", true)], deed := "gives the selected EPS NAS algorithms", done := true }
  broken := { roles := ["AMF"], facts := [("the network supports interworking with the N26 interface", true)], deed := "gives the selected EPS NAS algorithms", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsAlgorithmsAreGiven.watch : Watch epsAlgorithmsAreGiven where read := onProtectedOccasion "sends a NAS SECURITY MODE COMMAND" epsAlgorithmsAreGivenCases

def ueVerifiesTheCommandCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["checks that the UE security capabilities match the stored ones", "verifies the integrity with the NAS algorithm of the command and the key derived for it from the KAMF of the ngKSI"] }]

/-- The UE compares the capabilities of the command with its own, and checks the integrity of the command with the algorithm that it names and the key derived for this algorithm from the KAMF of the ngKSI. -/
abbrev ueVerifiesTheCommand : Rule (SecurityStep "receives a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩, ⟨"33.501", "6.8.1.1.2.2"⟩, ⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueVerifiesTheCommandCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "checks that the UE security capabilities match the stored ones", done := true }
  broken := { roles := ["UE"], deed := "checks that the UE security capabilities match the stored ones", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueVerifiesTheCommand.watch : Watch ueVerifiesTheCommand where read := onProtectedOccasion "receives a NAS SECURITY MODE COMMAND" ueVerifiesTheCommandCases

def flagBringsANewKeyCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the command has the K_AMF_change_flag"], deeds := ["derives a new KAMF as in A.13", "sets the NAS COUNTs to zero because of the flag"] }]

/-- With the flag, the UE derives a new KAMF as A.13 says and sets its NAS COUNTs to zero. -/
abbrev flagBringsANewKey : Rule (SecurityStep "receives a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase flagBringsANewKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the command has the K_AMF_change_flag", true)], deed := "derives a new KAMF as in A.13", done := true }
  broken := { roles := ["UE"], facts := [("the command has the K_AMF_change_flag", true)], deed := "derives a new KAMF as in A.13", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagBringsANewKey.watch : Watch flagBringsANewKey where read := onProtectedOccasion "receives a NAS SECURITY MODE COMMAND" flagBringsANewKeyCases

def noFlagNoHorizontalKeyCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the command has the K_AMF_change_flag"], deeds := ["derives a new KAMF as in A.13", "sets the NAS COUNTs to zero because of the flag"] }]

/-- Without the flag it does neither. -/
abbrev noFlagNoHorizontalKey : Rule (SecurityStep "receives a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFlagNoHorizontalKeyCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the command has the K_AMF_change_flag", false)], deed := "derives a new KAMF as in A.13", done := false }
  broken := { roles := ["UE"], facts := [("the command has the K_AMF_change_flag", false)], deed := "derives a new KAMF as in A.13", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFlagNoHorizontalKey.watch : Watch noFlagNoHorizontalKey where read := onProtectedOccasion "receives a NAS SECURITY MODE COMMAND" noFlagNoHorizontalKeyCases

def ueStartsNasProtectionCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the verification of the command is successful"], deeds := ["starts NAS integrity protection and ciphering and deciphering with the context of the ngKSI"] }]

/-- After a successful verification, the UE starts to protect the integrity of NAS, to cipher and to decipher, with the context of the ngKSI. -/
abbrev ueStartsNasProtection : Rule (SecurityStep "receives a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStartsNasProtectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the verification of the command is successful", true)], deed := "starts NAS integrity protection and ciphering and deciphering with the context of the ngKSI", done := true }
  broken := { roles := ["UE"], facts := [("the verification of the command is successful", true)], deed := "starts NAS integrity protection and ciphering and deciphering with the context of the ngKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStartsNasProtection.watch : Watch ueStartsNasProtection where read := onProtectedOccasion "receives a NAS SECURITY MODE COMMAND" ueStartsNasProtectionCases

def ueDoesNotStartUnverifiedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the verification of the command is successful"], deeds := ["starts NAS integrity protection and ciphering and deciphering with the context of the ngKSI"] }]

/-- After a failed one it does not. -/
abbrev ueDoesNotStartUnverified : Rule (SecurityStep "receives a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDoesNotStartUnverifiedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the verification of the command is successful", false)], deed := "starts NAS integrity protection and ciphering and deciphering with the context of the ngKSI", done := false }
  broken := { roles := ["UE"], facts := [("the verification of the command is successful", false)], deed := "starts NAS integrity protection and ciphering and deciphering with the context of the ngKSI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDoesNotStartUnverified.watch : Watch ueDoesNotStartUnverified where read := onProtectedOccasion "receives a NAS SECURITY MODE COMMAND" ueDoesNotStartUnverifiedCases

def ueStoresEpsAlgorithmsCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the verification of the command is successful", "the command gives selected EPS NAS algorithms"], deeds := ["stores the EPS NAS algorithms for use after mobility to EPS"] }]

/-- The UE stores the EPS algorithms that the command gives, for use after a move to EPS over N26. -/
abbrev ueStoresEpsAlgorithms : Rule (SecurityStep "receives a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStoresEpsAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the verification of the command is successful", true), ("the command gives selected EPS NAS algorithms", true)], deed := "stores the EPS NAS algorithms for use after mobility to EPS", done := true }
  broken := { roles := ["UE"], facts := [("the verification of the command is successful", true), ("the command gives selected EPS NAS algorithms", true)], deed := "stores the EPS NAS algorithms for use after mobility to EPS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStoresEpsAlgorithms.watch : Watch ueStoresEpsAlgorithms where read := onProtectedOccasion "receives a NAS SECURITY MODE COMMAND" ueStoresEpsAlgorithmsCases

def ueAnswersByTheVerificationCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the verification of the command is successful"], deeds := ["sends a NAS SECURITY MODE COMPLETE"] },
   { who := ["UE"], so := ["the verification of the command is successful", "the AMF requested the PEI in the command"], deeds := ["gives the PEI in the NAS SECURITY MODE COMPLETE"] },
   { who := ["UE"], no := ["the verification of the command is successful", "sending the reject would wrap the uplink NAS COUNT"], deeds := ["sends a NAS SECURITY MODE REJECT"] }]

/-- The UE answers a command that it verified with a NAS SECURITY MODE COMPLETE, and any other with a NAS SECURITY MODE REJECT. It gives its PEI in the first if the AMF asked for it. -/
abbrev ueAnswersByTheVerification : Rule (SecurityStep "answers a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAnswersByTheVerificationCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the verification of the command is successful", true)], deed := "sends a NAS SECURITY MODE COMPLETE", done := true }
  broken := { roles := ["UE"], facts := [("the verification of the command is successful", true)], deed := "sends a NAS SECURITY MODE COMPLETE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAnswersByTheVerification.watch : Watch ueAnswersByTheVerification where read := onProtectedOccasion "answers a NAS SECURITY MODE COMMAND" ueAnswersByTheVerificationCases

def ueDoesNotMixItsAnswersCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the verification of the command is successful"], deeds := ["sends a NAS SECURITY MODE COMPLETE"] },
   { who := ["UE"], so := ["the verification of the command is successful"], deeds := ["sends a NAS SECURITY MODE REJECT"] }]

/-- No NAS SECURITY MODE COMPLETE follows a failed verification, and no NAS SECURITY MODE REJECT a successful one. -/
abbrev ueDoesNotMixItsAnswers : Rule (SecurityStep "answers a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDoesNotMixItsAnswersCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the verification of the command is successful", false)], deed := "sends a NAS SECURITY MODE COMPLETE", done := false }
  broken := { roles := ["UE"], facts := [("the verification of the command is successful", false)], deed := "sends a NAS SECURITY MODE COMPLETE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDoesNotMixItsAnswers.watch : Watch ueDoesNotMixItsAnswers where read := onProtectedOccasion "answers a NAS SECURITY MODE COMMAND" ueDoesNotMixItsAnswersCases

def completeMayHoldTheInitialMessageCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the verification of the command is successful", "6.4.6 asks for the complete initial NAS message"], deeds := ["gives the complete initial NAS message in the NAS SECURITY MODE COMPLETE"] }]

/-- The NAS SECURITY MODE COMPLETE may hold the complete initial NAS message, in the cases of 6.4.6. -/
abbrev completeMayHoldTheInitialMessage : Rule (SecurityStep "answers a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase completeMayHoldTheInitialMessageCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the verification of the command is successful", true), ("6.4.6 asks for the complete initial NAS message", true)], deed := "gives the complete initial NAS message in the NAS SECURITY MODE COMPLETE", done := true }
  broken := { roles := ["UE"], facts := [("the verification of the command is successful", true), ("6.4.6 asks for the complete initial NAS message", true)], deed := "gives the complete initial NAS message in the NAS SECURITY MODE COMPLETE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeMayHoldTheInitialMessage.watch : Watch completeMayHoldTheInitialMessage where read := onProtectedOccasion "answers a NAS SECURITY MODE COMMAND" completeMayHoldTheInitialMessageCases

def rejectUsesThePreviousContextCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it had a 5G NAS security context before the command"], no := ["the verification of the command is successful"], deeds := ["protects the NAS SECURITY MODE REJECT with the previous context", "protects the subsequent NAS messages with the previous context"] }]

/-- The NAS SECURITY MODE REJECT and all the NAS messages after it are protected with the context that was in use before the command. -/
abbrev rejectUsesThePreviousContext : Rule (SecurityStep "answers a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rejectUsesThePreviousContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it had a 5G NAS security context before the command", true), ("the verification of the command is successful", false)], deed := "protects the NAS SECURITY MODE REJECT with the previous context", done := true }
  broken := { roles := ["UE"], facts := [("it had a 5G NAS security context before the command", true), ("the verification of the command is successful", false)], deed := "protects the NAS SECURITY MODE REJECT with the previous context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectUsesThePreviousContext.watch : Watch rejectUsesThePreviousContext where read := onProtectedOccasion "answers a NAS SECURITY MODE COMMAND" rejectUsesThePreviousContextCases

def rejectStaysUnprotectedWithoutOneCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the verification of the command is successful", "it had a 5G NAS security context before the command"], deeds := ["protects the NAS SECURITY MODE REJECT"] }]

/-- If there was none, the NAS SECURITY MODE REJECT stays unprotected. -/
abbrev rejectStaysUnprotectedWithoutOne : Rule (SecurityStep "answers a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rejectStaysUnprotectedWithoutOneCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the verification of the command is successful", false), ("it had a 5G NAS security context before the command", false)], deed := "protects the NAS SECURITY MODE REJECT", done := false }
  broken := { roles := ["UE"], facts := [("the verification of the command is successful", false), ("it had a 5G NAS security context before the command", false)], deed := "protects the NAS SECURITY MODE REJECT", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectStaysUnprotectedWithoutOne.watch : Watch rejectStaysUnprotectedWithoutOne where read := onProtectedOccasion "answers a NAS SECURITY MODE COMMAND" rejectStaysUnprotectedWithoutOneCases

def amfChecksTheCompleteCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["deciphers the message with the key and algorithm of the command", "checks the integrity of the message with the key and algorithm of the command"] },
   { who := ["AMF"], so := ["KAMF has been derived horizontally"], deeds := ["sets the NAS COUNTs to zero"] }]

/-- The AMF deciphers this message and checks its integrity with the key and the algorithm of the command. If it derived KAMF horizontally, it sets the NAS COUNTs to zero. -/
abbrev amfChecksTheComplete : Rule (SecurityStep "receives a NAS SECURITY MODE COMPLETE") where
  sources := [⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfChecksTheCompleteCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "deciphers the message with the key and algorithm of the command", done := true }
  broken := { roles := ["AMF"], deed := "deciphers the message with the key and algorithm of the command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfChecksTheComplete.watch : Watch amfChecksTheComplete where read := onProtectedOccasion "receives a NAS SECURITY MODE COMPLETE" amfChecksTheCompleteCases

/-! ## the AS security mode command procedure (33.501 6.7.4) -/

def asCommandMayOpenSignallingCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["triggers an AS SMC procedure for a secure RRC signalling-only connection"] }]

/-- The gNB or the ng-eNB can run an AS security mode command procedure to have a secure connection for RRC signalling alone. -/
abbrev asCommandMayOpenSignalling : Rule (SecurityStep "has a UE that registers or establishes a PDU session") where
  sources := [⟨"33.501", "6.7.4"⟩]
  strength := .may
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase asCommandMayOpenSignallingCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "triggers an AS SMC procedure for a secure RRC signalling-only connection", done := true }
  broken := { roles := ["NG-RAN"], deed := "triggers an AS SMC procedure for a secure RRC signalling-only connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asCommandMayOpenSignalling.watch : Watch asCommandMayOpenSignalling where read := onProtectedOccasion "has a UE that registers or establishes a PDU session" asCommandMayOpenSignallingCases

def asCommandIsCompleteCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["gives the selected RRC and UP encryption and integrity algorithms in the command", "protects the integrity of the command with the RRC integrity key of the current KgNB", "starts RRC downlink ciphering after it has sent the command"] },
   { who := ["NG-RAN"], so := ["the AS SECURITY MODE COMPLETE has been received and verified"], deeds := ["starts RRC uplink deciphering"] }]

/-- The node sends an AS SECURITY MODE COMMAND with the ciphering and integrity algorithms selected for RRC and for user data, and its integrity protected with the RRC integrity key of the present KgNB. It ciphers RRC downlink after that, and deciphers RRC uplink once it has received the answer and verified it. -/
abbrev asCommandIsComplete : Rule (SecurityStep "runs an AS SMC procedure with a UE") where
  sources := [⟨"33.501", "6.7.4"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase asCommandIsCompleteCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "gives the selected RRC and UP encryption and integrity algorithms in the command", done := true }
  broken := { roles := ["NG-RAN"], deed := "gives the selected RRC and UP encryption and integrity algorithms in the command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asCommandIsComplete.watch : Watch asCommandIsComplete where read := onProtectedOccasion "runs an AS SMC procedure with a UE" asCommandIsCompleteCases

def ranDoesNotDecipherTooEarlyCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["the AS SECURITY MODE COMPLETE has been received and verified"], deeds := ["starts RRC uplink deciphering"] }]

/-- Before this, the node does not decipher RRC uplink. -/
abbrev ranDoesNotDecipherTooEarly : Rule (SecurityStep "runs an AS SMC procedure with a UE") where
  sources := [⟨"33.501", "6.7.4"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase ranDoesNotDecipherTooEarlyCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("the AS SECURITY MODE COMPLETE has been received and verified", false)], deed := "starts RRC uplink deciphering", done := false }
  broken := { roles := ["NG-RAN"], facts := [("the AS SECURITY MODE COMPLETE has been received and verified", false)], deed := "starts RRC uplink deciphering", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranDoesNotDecipherTooEarly.watch : Watch ranDoesNotDecipherTooEarly where read := onProtectedOccasion "runs an AS SMC procedure with a UE" ranDoesNotDecipherTooEarlyCases

def asCommandIsForInitialSetupCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["it is the initial context setup of a UE that goes from RRC_IDLE to RRC_CONNECTED"], deeds := ["starts the AS SMC procedure"] }]

/-- This procedure serves only at the initial context setup, to take an initial KgNB into use when the UE leaves RRC_IDLE for RRC_CONNECTED. -/
abbrev asCommandIsForInitialSetup : Rule (SecurityStep "is about to start an AS SMC procedure") where
  sources := [⟨"33.501", "6.7.4"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase asCommandIsForInitialSetupCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("it is the initial context setup of a UE that goes from RRC_IDLE to RRC_CONNECTED", false)], deed := "starts the AS SMC procedure", done := false }
  broken := { roles := ["NG-RAN"], facts := [("it is the initial context setup of a UE that goes from RRC_IDLE to RRC_CONNECTED", false)], deed := "starts the AS SMC procedure", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asCommandIsForInitialSetup.watch : Watch asCommandIsForInitialSetup where read := onProtectedOccasion "is about to start an AS SMC procedure" asCommandIsForInitialSetupCases

def ueCompletesTheAsProcedureCases : List SecurityCase :=
  [{ who := ["UE"], so := ["every check of the command is successful"], deeds := ["starts RRC downlink deciphering", "sends the AS SECURITY MODE COMPLETE", "protects the integrity of the answer with the RRC algorithm of the command and the RRC integrity key of the current KgNB", "starts RRC uplink ciphering after it has sent the AS SECURITY MODE COMPLETE"] }]

/-- After a successful verification, the UE deciphers RRC downlink. It answers with an AS SECURITY MODE COMPLETE, whose integrity is protected with the RRC algorithm of the command and the RRC integrity key of the present KgNB, and ciphers RRC uplink after that. -/
abbrev ueCompletesTheAsProcedure : Rule (SecurityStep "receives an AS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueCompletesTheAsProcedureCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("every check of the command is successful", true)], deed := "starts RRC downlink deciphering", done := true }
  broken := { roles := ["UE"], facts := [("every check of the command is successful", true)], deed := "starts RRC downlink deciphering", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueCompletesTheAsProcedure.watch : Watch ueCompletesTheAsProcedure where read := onProtectedOccasion "receives an AS SECURITY MODE COMMAND" ueCompletesTheAsProcedureCases

def ueReportsAFailedCheckCases : List SecurityCase :=
  [{ who := ["UE"], no := ["every check of the command is successful"], deeds := ["replies with an unprotected security mode failure message"] }]

/-- If one of its checks fails, the UE answers with a security mode failure message, without protection. -/
abbrev ueReportsAFailedCheck : Rule (SecurityStep "receives an AS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueReportsAFailedCheckCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("every check of the command is successful", false)], deed := "replies with an unprotected security mode failure message", done := true }
  broken := { roles := ["UE"], facts := [("every check of the command is successful", false)], deed := "replies with an unprotected security mode failure message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReportsAFailedCheck.watch : Watch ueReportsAFailedCheck where read := onProtectedOccasion "receives an AS SECURITY MODE COMMAND" ueReportsAFailedCheckCases

def ueStartsNothingAfterAFailedCheckCases : List SecurityCase :=
  [{ who := ["UE"], no := ["every check of the command is successful"], deeds := ["starts RRC downlink deciphering", "sends the AS SECURITY MODE COMPLETE", "starts RRC uplink ciphering after it has sent the AS SECURITY MODE COMPLETE"] },
   { who := ["UE"], so := ["every check of the command is successful"], deeds := ["replies with an unprotected security mode failure message"] }]

/-- It then starts neither deciphering nor ciphering, and does not send the AS SECURITY MODE COMPLETE. After a successful verification it sends no failure message. -/
abbrev ueStartsNothingAfterAFailedCheck : Rule (SecurityStep "receives an AS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStartsNothingAfterAFailedCheckCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("every check of the command is successful", false)], deed := "starts RRC downlink deciphering", done := false }
  broken := { roles := ["UE"], facts := [("every check of the command is successful", false)], deed := "starts RRC downlink deciphering", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStartsNothingAfterAFailedCheck.watch : Watch ueStartsNothingAfterAFailedCheck where read := onProtectedOccasion "receives an AS SECURITY MODE COMMAND" ueStartsNothingAfterAFailedCheckCases

end FiveG.Security
