import FiveG.Security.Events

/-! What the annexes on the schemes that conceal the SUPI (33.501 C) and on the algorithms (33.501 D) ask of a node, apart from the values that it computes, which are in `SchemeComputations.lean`.
"SEC 1" and "SEC 2" are the two standards of SECG. That a home operator takes care with schemes of its own for small groups is its decision. The test data of C.4 check the computations; D.4 only says where test data are. -/
namespace FiveG.Security

/-! ## Schemes (33.501 C) -/

def oversizedSuciIsNotSentCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends the SUCI"] }]

/-- The UE does not send a SUCI that is larger than its scheme allows. -/
abbrev oversizedSuciIsNotSent : Rule (SecurityStep "has a SUCI whose scheme output is larger than the maximum size") where
  sources := [⟨"33.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oversizedSuciIsNotSentCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "sends the SUCI", done := false }
  broken := { roles := ["UE"], deed := "sends the SUCI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oversizedSuciIsNotSent.watch : Watch oversizedSuciIsNotSent where read := onOccasion "has a SUCI whose scheme output is larger than the maximum size" oversizedSuciIsNotSentCases

def oversizedSuciMayBeRejectedCases : List SecurityCase :=
  [{ who := ["AMF", "AUSF", "UDM"], deeds := ["rejects the SUCI"] }]

/-- The network may reject it. -/
abbrev oversizedSuciMayBeRejected : Rule (SecurityStep "receives a SUCI whose scheme output is larger than the maximum size") where
  sources := [⟨"33.501", "C.1"⟩]
  strength := .may
  actors := ["AMF", "AUSF", "UDM"]
  applies x := x.inCase oversizedSuciMayBeRejectedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "rejects the SUCI", done := true }
  broken := { roles := ["AMF"], deed := "rejects the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oversizedSuciMayBeRejected.watch : Watch oversizedSuciMayBeRejected where read := onOccasion "receives a SUCI whose scheme output is larger than the maximum size" oversizedSuciMayBeRejectedCases

def nullSuciNeedNotBeFreshCases : List SecurityCase :=
  [{ who := ["UE", "ME", "USIM"], deeds := ["gives the same scheme output as before"] }]

/-- With the null scheme a new SUCI can be equal to one of before, as nothing is hidden. -/
abbrev nullSuciNeedNotBeFresh : Rule (SecurityStep "generates a new SUCI with the null-scheme") where
  sources := [⟨"33.501", "C.2"⟩]
  strength := .may
  actors := ["UE", "ME", "USIM"]
  applies x := x.inCase nullSuciNeedNotBeFreshCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "gives the same scheme output as before", done := true }
  broken := { roles := ["UE"], deed := "gives the same scheme output as before", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullSuciNeedNotBeFresh.watch : Watch nullSuciNeedNotBeFresh where read := onOccasion "generates a new SUCI with the null-scheme" nullSuciNeedNotBeFreshCases

def profilesAreImplementedCases : List SecurityCase :=
  [{ who := ["ME", "SIDF"], deeds := ["implements Profile A", "implements Profile B"] }]

/-- The ME and the SIDF implement both profiles. -/
abbrev profilesAreImplemented : Rule (SecurityStep "declares which ECIES profiles it implements") where
  sources := [⟨"33.501", "C.3.4.1"⟩, ⟨"33.501", "C.3.4.2"⟩]
  strength := .must
  actors := ["ME", "SIDF"]
  applies x := x.inCase profilesAreImplementedCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "implements Profile A", done := true }
  broken := { roles := ["ME"], deed := "implements Profile A", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profilesAreImplemented.watch : Watch profilesAreImplemented where read := onOccasion "declares which ECIES profiles it implements" profilesAreImplementedCases

def eciesFollowsItsStandardsCases : List SecurityCase :=
  [{ who := ["UE", "ME", "USIM", "SIDF"], deeds := ["follows SEC 1 and SEC 2", "uses a named curve over a prime field"] }]

/-- ECIES is that of SEC 1 and SEC 2, with the terms and steps of their version 2 where the annex says nothing else, and with named curves over prime fields. -/
abbrev eciesFollowsItsStandards : Rule (SecurityStep "runs ECIES on the SUPI or on a SUCI") where
  sources := [⟨"33.501", "C.3.1"⟩, ⟨"33.501", "C.3.4.0"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM", "SIDF"]
  applies x := x.inCase eciesFollowsItsStandardsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "follows SEC 1 and SEC 2", done := true }
  broken := { roles := ["UE"], deed := "follows SEC 1 and SEC 2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eciesFollowsItsStandards.watch : Watch eciesFollowsItsStandards where read := onOccasion "runs ECIES on the SUPI or on a SUCI" eciesFollowsItsStandardsCases

def oldEciesIsNotUsedCases : List SecurityCase :=
  [{ who := ["UE", "ME", "USIM", "SIDF"], deeds := ["uses the backwards compatibility mode"] }]

/-- The mode compatible with version 1 is not used. -/
abbrev oldEciesIsNotUsed : Rule (SecurityStep "runs ECIES on the SUPI or on a SUCI") where
  sources := [⟨"33.501", "C.3.4.0"⟩, ⟨"33.501", "C.3.4.1"⟩, ⟨"33.501", "C.3.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM", "SIDF"]
  applies x := x.inCase oldEciesIsNotUsedCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "uses the backwards compatibility mode", done := false }
  broken := { roles := ["UE"], deed := "uses the backwards compatibility mode", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldEciesIsNotUsed.watch : Watch oldEciesIsNotUsed where read := onOccasion "runs ECIES on the SUPI or on a SUCI" oldEciesIsNotUsedCases

def usernameIsInUtf8Cases : List SecurityCase :=
  [{ who := ["UE", "ME", "USIM"], deeds := ["encodes it in UTF-8 with Normalization Form KC as in 33.220 B.2.1.2"] }]

/-- The username is encoded as 33.220 B.2.1.2 says: UTF-8, with Normalization Form KC. -/
abbrev usernameIsInUtf8 : Rule (SecurityStep "constructs the scheme-input from a SUPI that is a network specific identifier") where
  sources := [⟨"33.501", "C.3.1"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM"]
  applies x := x.inCase usernameIsInUtf8Cases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "encodes it in UTF-8 with Normalization Form KC as in 33.220 B.2.1.2", done := true }
  broken := { roles := ["UE"], deed := "encodes it in UTF-8 with Normalization Form KC as in 33.220 B.2.1.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usernameIsInUtf8.watch : Watch usernameIsInUtf8 where read := onOccasion "constructs the scheme-input from a SUPI that is a network specific identifier" usernameIsInUtf8Cases

def freshSuciHasItsKeysCases : List SecurityCase :=
  [{ who := ["UE", "ME", "USIM"], deeds := ["uses the provisioned public key of the home network", "generates a fresh ECC ephemeral key pair according to the provisioned ECIES parameters", "follows the encryption operation of SEC 1 with the changes of C.3.2"] }]

/-- The UE takes the public key that was provisioned, a new ephemeral pair, and the parameters that the home network provisioned, and runs the encryption of SEC 1 5.1.3 with the changes of the annex. -/
abbrev freshSuciHasItsKeys : Rule (SecurityStep "computes a fresh SUCI with ECIES") where
  sources := [⟨"33.501", "C.3.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM"]
  applies x := x.inCase freshSuciHasItsKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the provisioned public key of the home network", done := true }
  broken := { roles := ["UE"], deed := "uses the provisioned public key of the home network", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def freshSuciHasItsKeys.watch : Watch freshSuciHasItsKeys where read := onOccasion "computes a fresh SUCI with ECIES" freshSuciHasItsKeysCases

def ephemeralPairIsNotUsedTwiceCases : List SecurityCase :=
  [{ who := ["UE", "ME", "USIM"], deeds := ["uses an ephemeral key pair of an earlier SUCI"] }]

/-- An ephemeral pair of an earlier SUCI is not fresh. -/
abbrev ephemeralPairIsNotUsedTwice : Rule (SecurityStep "computes a fresh SUCI with ECIES") where
  sources := [⟨"33.501", "C.3.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM"]
  applies x := x.inCase ephemeralPairIsNotUsedTwiceCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "uses an ephemeral key pair of an earlier SUCI", done := false }
  broken := { roles := ["UE"], deed := "uses an ephemeral key pair of an earlier SUCI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ephemeralPairIsNotUsedTwice.watch : Watch ephemeralPairIsNotUsedTwice where read := onOccasion "computes a fresh SUCI with ECIES" ephemeralPairIsNotUsedTwiceCases

def suciIsOpenedWithItsKeysCases : List SecurityCase :=
  [{ who := ["SIDF"], deeds := ["uses the received ephemeral public key of the UE", "uses the private key of the home network", "follows the decryption operation of SEC 1 with the changes of C.3.3"] }]

/-- The home network takes the ephemeral public key that it received and its own private key, and runs the decryption of SEC 1 5.1.4 with the changes of the annex. -/
abbrev suciIsOpenedWithItsKeys : Rule (SecurityStep "de-conceals a SUCI made with ECIES") where
  sources := [⟨"33.501", "C.3.3"⟩]
  strength := .must
  actors := ["SIDF"]
  applies x := x.inCase suciIsOpenedWithItsKeysCases
  demands x := x.done = true
  respected := { roles := ["SIDF"], deed := "uses the received ephemeral public key of the UE", done := true }
  broken := { roles := ["SIDF"], deed := "uses the received ephemeral public key of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suciIsOpenedWithItsKeys.watch : Watch suciIsOpenedWithItsKeys where read := onOccasion "de-conceals a SUCI made with ECIES" suciIsOpenedWithItsKeysCases

/-! ## Algorithms (33.501 D) -/

def nullCipheringIsProcessedAlikeCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB", "AMF"], deeds := ["performs all other processing exactly as with the other ciphering algorithms"] }]

/-- Apart from its keystream, NEA0 goes with the same processing as the others. -/
abbrev nullCipheringIsProcessedAlike : Rule (SecurityStep "ciphers or deciphers with NEA0") where
  sources := [⟨"33.501", "D.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase nullCipheringIsProcessedAlikeCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "performs all other processing exactly as with the other ciphering algorithms", done := true }
  broken := { roles := ["UE"], deed := "performs all other processing exactly as with the other ciphering algorithms", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullCipheringIsProcessedAlike.watch : Watch nullCipheringIsProcessedAlike where read := onOccasion "ciphers or deciphers with NEA0" nullCipheringIsProcessedAlikeCases

def nullKeystreamNeedsTheLengthOnlyCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB", "AMF"], deeds := ["requires another input parameter than LENGTH to generate the KEYSTREAM"] }]

/-- To make its keystream, nothing but LENGTH is required. -/
abbrev nullKeystreamNeedsTheLengthOnly : Rule (SecurityStep "ciphers or deciphers with NEA0") where
  sources := [⟨"33.501", "D.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase nullKeystreamNeedsTheLengthOnlyCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "requires another input parameter than LENGTH to generate the KEYSTREAM", done := false }
  broken := { roles := ["UE"], deed := "requires another input parameter than LENGTH to generate the KEYSTREAM", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullKeystreamNeedsTheLengthOnly.watch : Watch nullKeystreamNeedsTheLengthOnly where read := onOccasion "ciphers or deciphers with NEA0" nullKeystreamNeedsTheLengthOnlyCases

def nullIntegrityIsProcessedAlikeCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB", "AMF"], deeds := ["performs the other processing exactly as with the other integrity algorithms"] }]

/-- NIA0 too goes with the same processing as the others, replay protection and the check of the MAC excepted. -/
abbrev nullIntegrityIsProcessedAlike : Rule (SecurityStep "protects or checks integrity with NIA0") where
  sources := [⟨"33.501", "D.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase nullIntegrityIsProcessedAlikeCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "performs the other processing exactly as with the other integrity algorithms", done := true }
  broken := { roles := ["UE"], deed := "performs the other processing exactly as with the other integrity algorithms", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullIntegrityIsProcessedAlike.watch : Watch nullIntegrityIsProcessedAlike where read := onOccasion "protects or checks integrity with NIA0" nullIntegrityIsProcessedAlikeCases

def nullIntegrityHasNoReplayProtectionCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB", "AMF"], deeds := ["activates replay protection"] }]

/-- Replay protection is not active with NIA0. -/
abbrev nullIntegrityHasNoReplayProtection : Rule (SecurityStep "protects or checks integrity with NIA0") where
  sources := [⟨"33.501", "D.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase nullIntegrityHasNoReplayProtectionCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "activates replay protection", done := false }
  broken := { roles := ["UE"], deed := "activates replay protection", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullIntegrityHasNoReplayProtection.watch : Watch nullIntegrityHasNoReplayProtection where read := onOccasion "protects or checks integrity with NIA0" nullIntegrityHasNoReplayProtectionCases

def nullMacIsNotCheckedCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB", "AMF"], so := ["it is the receiver"], deeds := ["checks the received MAC"] }]

/-- The receiver of a message does not check its MAC. -/
abbrev nullMacIsNotChecked : Rule (SecurityStep "protects or checks integrity with NIA0") where
  sources := [⟨"33.501", "D.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase nullMacIsNotCheckedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it is the receiver", true)], deed := "checks the received MAC", done := false }
  broken := { roles := ["UE"], facts := [("it is the receiver", true)], deed := "checks the received MAC", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullMacIsNotChecked.watch : Watch nullMacIsNotChecked where read := onOccasion "protects or checks integrity with NIA0" nullMacIsNotCheckedCases

def signallingHasNoNullIntegrityCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB"], so := ["it is a signalling radio bearer"], no := ["it is for an unauthenticated emergency session of an unauthenticated UE in LSM"], deeds := ["uses NIA0"] }]

/-- NIA0 is not used for a signalling bearer, except in an unauthenticated emergency session of an unauthenticated UE in limited service mode. -/
abbrev signallingHasNoNullIntegrity : Rule (SecurityStep "selects or applies an integrity algorithm for a radio bearer") where
  sources := [⟨"33.501", "D.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB"]
  applies x := x.inCase signallingHasNoNullIntegrityCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it is a signalling radio bearer", true), ("it is for an unauthenticated emergency session of an unauthenticated UE in LSM", false)], deed := "uses NIA0", done := false }
  broken := { roles := ["UE"], facts := [("it is a signalling radio bearer", true), ("it is for an unauthenticated emergency session of an unauthenticated UE in LSM", false)], deed := "uses NIA0", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signallingHasNoNullIntegrity.watch : Watch signallingHasNoNullIntegrity where read := onOccasion "selects or applies an integrity algorithm for a radio bearer" signallingHasNoNullIntegrityCases

def dataHaveNoNullIntegrityCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB"], no := ["it is a signalling radio bearer"], deeds := ["uses NIA0"] }]

/-- For the other bearers, those of data, it is never used. -/
abbrev dataHaveNoNullIntegrity : Rule (SecurityStep "selects or applies an integrity algorithm for a radio bearer") where
  sources := [⟨"33.501", "D.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB"]
  applies x := x.inCase dataHaveNoNullIntegrityCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it is a signalling radio bearer", false)], deed := "uses NIA0", done := false }
  broken := { roles := ["UE"], facts := [("it is a signalling radio bearer", false)], deed := "uses NIA0", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataHaveNoNullIntegrity.watch : Watch dataHaveNoNullIntegrity where read := onOccasion "selects or applies an integrity algorithm for a radio bearer" dataHaveNoNullIntegrityCases

def plaintextIsRecoveredCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB", "AMF"], deeds := ["generates the same keystream with the same input parameters and adds it bit per bit to the ciphertext"] }]

/-- The same keystream, made from the same inputs and added again, gives the plaintext back. -/
abbrev plaintextIsRecovered : Rule (SecurityStep "receives data ciphered with an NEA") where
  sources := [⟨"33.501", "D.2.1.1"⟩]
  strength := .may
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase plaintextIsRecoveredCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "generates the same keystream with the same input parameters and adds it bit per bit to the ciphertext", done := true }
  broken := { roles := ["UE"], deed := "generates the same keystream with the same input parameters and adds it bit per bit to the ciphertext", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plaintextIsRecovered.watch : Watch plaintextIsRecovered where read := onOccasion "receives data ciphered with an NEA" plaintextIsRecoveredCases

def macIsAppendedCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB", "AMF"], deeds := ["computes a 32-bit message authentication code with the NIA", "appends the code to the message"] }]

/-- The sender computes the MAC and appends it to the message. -/
abbrev macIsAppended : Rule (SecurityStep "sends a message protected by an NIA") where
  sources := [⟨"33.501", "D.3.1.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase macIsAppendedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "computes a 32-bit message authentication code with the NIA", done := true }
  broken := { roles := ["UE"], deed := "computes a 32-bit message authentication code with the NIA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macIsAppended.watch : Watch macIsAppended where read := onOccasion "sends a message protected by an NIA" macIsAppendedCases

def macIsComparedCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB", "AMF"], deeds := ["computes the expected code in the same way as the sender", "verifies the integrity by comparing it to the received code"] }]

/-- The receiver computes the expected MAC as the sender did, and compares it with the one that came. -/
abbrev macIsCompared : Rule (SecurityStep "receives a message protected by an NIA other than NIA0") where
  sources := [⟨"33.501", "D.3.1.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase macIsComparedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "computes the expected code in the same way as the sender", done := true }
  broken := { roles := ["UE"], deed := "computes the expected code in the same way as the sender", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macIsCompared.watch : Watch macIsCompared where read := onOccasion "receives a message protected by an NIA other than NIA0" macIsComparedCases

def algorithmsAreThoseOfEpsCases : List SecurityCase :=
  [{ who := ["UE", "gNB", "ng-eNB", "AMF"], so := ["it is 128-NEA1"], deeds := ["computes exactly 128-EEA1 of 33.401"] },
   { who := ["UE", "gNB", "ng-eNB", "AMF"], so := ["it is 128-NEA2"], deeds := ["computes exactly 128-EEA2 of 33.401"] },
   { who := ["UE", "gNB", "ng-eNB", "AMF"], so := ["it is 128-NEA3"], deeds := ["computes exactly 128-EEA3 of 33.401"] },
   { who := ["UE", "gNB", "ng-eNB", "AMF"], so := ["it is 128-NIA1"], deeds := ["computes exactly 128-EIA1 of 33.401"] },
   { who := ["UE", "gNB", "ng-eNB", "AMF"], so := ["it is 128-NIA2"], deeds := ["computes exactly 128-EIA2 of 33.401"] },
   { who := ["UE", "gNB", "ng-eNB", "AMF"], so := ["it is 128-NIA3"], deeds := ["computes exactly 128-EIA3 of 33.401"] }]

/-- The three algorithms of each kind are those of EPS, in annex B of 33.401: SNOW 3G for 1, AES for 2, ZUC for 3. -/
abbrev algorithmsAreThoseOfEps : Rule (SecurityStep "computes a 128-bit algorithm for ciphering or integrity") where
  sources := [⟨"33.501", "D.2.1.2"⟩, ⟨"33.501", "D.2.1.3"⟩, ⟨"33.501", "D.2.1.4"⟩, ⟨"33.501", "D.3.1.2"⟩, ⟨"33.501", "D.3.1.3"⟩, ⟨"33.501", "D.3.1.4"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase algorithmsAreThoseOfEpsCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is 128-NEA1", true)], deed := "computes exactly 128-EEA1 of 33.401", done := true }
  broken := { roles := ["UE"], facts := [("it is 128-NEA1", true)], deed := "computes exactly 128-EEA1 of 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmsAreThoseOfEps.watch : Watch algorithmsAreThoseOfEps where read := onOccasion "computes a 128-bit algorithm for ciphering or integrity" algorithmsAreThoseOfEpsCases

end FiveG.Security
