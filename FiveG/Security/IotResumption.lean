import FiveG.Security.Events

/-! How a UE of the Internet of Things resumes its suspended connection (33.501 6.16.2.3 and 6.16.2.4), the exposure of non-IP data (6.16.3), and the redirection of a UE to EPS (6.16.4). The source ng-eNB is the one that suspended the UE, the target ng-eNB the one where it comes back; one node can be both.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## resumption by the User Plane CIoT 5GS Optimisation: the request (33.501 6.16.2.3) -/

def iotResumeNamesTheContextCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends the request on SRB0", "includes the I-RNTI received in the RRC Release with rrc-suspend", "includes a ShortResumeMAC-I"] }]

/-- The request goes on SRB0, with the I-RNTI that came in the release of the source ng-eNB, and with a ShortResumeMAC-I. -/
abbrev iotResumeNamesTheContext : Rule (SecurityStep "sends an RRC Resume Request in CM-IDLE with suspend") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase iotResumeNamesTheContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends the request on SRB0", done := true }
  broken := { roles := ["UE"], deed := "sends the request on SRB0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotResumeNamesTheContext.watch : Watch iotResumeNamesTheContext where read := onOccasion "sends an RRC Resume Request in CM-IDLE with suspend" iotResumeNamesTheContextCases

def iotResumeHasNoIntegrityCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["protects the integrity of the request in PDCP"] }]

/-- The request as such has no integrity protection. -/
abbrev iotResumeHasNoIntegrity : Rule (SecurityStep "sends an RRC Resume Request in CM-IDLE with suspend") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase iotResumeHasNoIntegrityCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "protects the integrity of the request in PDCP", done := false }
  broken := { roles := ["UE"], deed := "protects the integrity of the request in PDCP", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotResumeHasNoIntegrity.watch : Watch iotResumeHasNoIntegrity where read := onOccasion "sends an RRC Resume Request in CM-IDLE with suspend" iotResumeHasNoIntegrityCases

def shortResumeMacHasItsInputsCases : List SecurityCase :=
  [{ who := ["UE", "ng-eNB"], deeds := ["uses the EIA of the stored AS security context", "sets KEY to the current KRRCint", "sets all the bits of BEARER to 1", "sets DIRECTION to 1", "sets all the bits of COUNT to 1", "sets MESSAGE to the VarShortResumeMAC-Input with source C-RNTI, source PCI, resume constant and target Cell-ID", "makes a token of 16 bits"] }]

/-- The UE, and the source ng-eNB that checks it, make a token of 16 bits with the integrity algorithm and the KRRCint of the stored context, over the source cell, the UE there, the cell of the request and a resume constant. -/
abbrev shortResumeMacHasItsInputs : Rule (SecurityStep "calculates a ShortResumeMAC-I") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["UE", "ng-eNB"]
  applies x := x.inCase shortResumeMacHasItsInputsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the EIA of the stored AS security context", done := true }
  broken := { roles := ["UE"], deed := "uses the EIA of the stored AS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shortResumeMacHasItsInputs.watch : Watch shortResumeMacHasItsInputs where read := onOccasion "calculates a ShortResumeMAC-I" shortResumeMacHasItsInputsCases

def iotKeysAreRenewedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives KNG-RAN* as in 6.9.2.1.1 and A.12 from the target PCI, the target EARFCN-DL and KgNB or NH", "derives KRRCint and KRRCenc from the new KNG-RAN*", "resets all PDCP COUNTs to 0", "activates the new AS keys in PDCP", "uses the new keys for the RRC messages that follow other than RRC Reject"] }]

/-- All that follows, but an RRC Reject, is protected with new keys: the UE derives KNG-RAN* for the target cell as in A.12, even if it comes back to the cell that it left, then its RRC keys, sets its PDCP COUNTs to zero and activates the keys. -/
abbrev iotKeysAreRenewed : Rule (SecurityStep "prepares the keys for what follows its RRC Resume Request") where
  sources := [⟨"33.501", "6.16.2.3"⟩, ⟨"33.501", "6.16.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase iotKeysAreRenewedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KNG-RAN* as in 6.9.2.1.1 and A.12 from the target PCI, the target EARFCN-DL and KgNB or NH", done := true }
  broken := { roles := ["UE"], deed := "derives KNG-RAN* as in 6.9.2.1.1 and A.12 from the target PCI, the target EARFCN-DL and KgNB or NH", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotKeysAreRenewed.watch : Watch iotKeysAreRenewed where read := onOccasion "prepares the keys for what follows its RRC Resume Request" iotKeysAreRenewedCases

/-- The cases of the rule of this name.
Differs: FiveG.Security.resumingUeMayDeriveUserKeysCases, the cases of a UE of the Internet of Things that resumes from CM-IDLE, a procedure of its own -/
def iotUserKeysAreOptionalCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives KUPenc from the new KNG-RAN*", "derives KUPint from the new KNG-RAN*"] }]

/-- Keys for user data are optional. -/
abbrev iotUserKeysAreOptional : Rule (SecurityStep "prepares the keys for what follows its RRC Resume Request") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase iotUserKeysAreOptionalCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KUPenc from the new KNG-RAN*", done := true }
  broken := { roles := ["UE"], deed := "derives KUPenc from the new KNG-RAN*", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotUserKeysAreOptional.watch : Watch iotUserKeysAreOptional where read := onOccasion "prepares the keys for what follows its RRC Resume Request" iotUserKeysAreOptionalCases

def iotTargetAsksTheSourceCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["extracts the I-RNTI from the request"] },
   { who := ["ng-eNB"], no := ["it is the source ng-eNB itself"], deeds := ["sends the source ng-eNB an Xn-AP Retrieve UE Context Request", "gives the I-RNTI, the ShortResumeMAC-I and the target Cell-ID in it"] }]

/-- The target ng-eNB finds the source ng-eNB by the I-RNTI, and asks it for the context with what it needs to check the request. -/
abbrev iotTargetAsksTheSource : Rule (SecurityStep "receives an RRC Resume Request as the target ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotTargetAsksTheSourceCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "extracts the I-RNTI from the request", done := true }
  broken := { roles := ["ng-eNB"], deed := "extracts the I-RNTI from the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotTargetAsksTheSource.watch : Watch iotTargetAsksTheSource where read := onOccasion "receives an RRC Resume Request as the target ng-eNB" iotTargetAsksTheSourceCases

def iotSourceChecksTheTokenCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["retrieves the stored UE context by the I-RNTI", "verifies the ShortResumeMAC-I with the KRRCint of the stored context"] }]

/-- The source ng-eNB finds the stored context by the I-RNTI, and checks the token with the KRRCint in it. -/
abbrev iotSourceChecksTheToken : Rule (SecurityStep "receives a Retrieve UE Context Request with a ShortResumeMAC-I") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotSourceChecksTheTokenCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "retrieves the stored UE context by the I-RNTI", done := true }
  broken := { roles := ["ng-eNB"], deed := "retrieves the stored UE context by the I-RNTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotSourceChecksTheToken.watch : Watch iotSourceChecksTheToken where read := onOccasion "receives a Retrieve UE Context Request with a ShortResumeMAC-I" iotSourceChecksTheTokenCases

def iotSourceGivesTheContextCases : List SecurityCase :=
  [{ who := ["ng-eNB"], so := ["the verification of the ShortResumeMAC-I is successful"], deeds := ["calculates KNG-RAN* from the target PCI, the target EARFCN-DL and its KgNB or NH", "answers with an Xn-AP Retrieve UE Context Response with the UE context and its 5G AS security context", "includes the new KNG-RAN* and its NCC", "includes the UE EPS security capabilities", "includes the UP security policy", "includes the UP security activation status", "includes the ciphering and integrity algorithms used with the source cell"] },
   { who := ["ng-eNB"], so := ["the verification of the ShortResumeMAC-I is successful", "it has an unused pair of {NCC, NH}"], deeds := ["derives KNG-RAN* vertically as in A.12"] },
   { who := ["ng-eNB"], so := ["the verification of the ShortResumeMAC-I is successful"], no := ["it has an unused pair of {NCC, NH}"], deeds := ["derives KNG-RAN* horizontally as in A.12"] }]

/-- After a successful check, it calculates KNG-RAN* for the target cell, from an unused NH or else from KgNB, and answers with the context: this key and its NCC, the capabilities of the UE, the policy for user data and what is active of it, and the algorithms in use. -/
abbrev iotSourceGivesTheContext : Rule (SecurityStep "receives a Retrieve UE Context Request with a ShortResumeMAC-I") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotSourceGivesTheContextCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("the verification of the ShortResumeMAC-I is successful", true)], deed := "calculates KNG-RAN* from the target PCI, the target EARFCN-DL and its KgNB or NH", done := true }
  broken := { roles := ["ng-eNB"], facts := [("the verification of the ShortResumeMAC-I is successful", true)], deed := "calculates KNG-RAN* from the target PCI, the target EARFCN-DL and its KgNB or NH", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotSourceGivesTheContext.watch : Watch iotSourceGivesTheContext where read := onOccasion "receives a Retrieve UE Context Request with a ShortResumeMAC-I" iotSourceGivesTheContextCases

def iotWrongTokenGetsNoContextCases : List SecurityCase :=
  [{ who := ["ng-eNB"], no := ["the verification of the ShortResumeMAC-I is successful"], deeds := ["answers with an Xn-AP Retrieve UE Context Response with the UE context and its 5G AS security context"] }]

/-- After a failed check, it does not give the context. -/
abbrev iotWrongTokenGetsNoContext : Rule (SecurityStep "receives a Retrieve UE Context Request with a ShortResumeMAC-I") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotWrongTokenGetsNoContextCases
  demands x := x.done = false
  respected := { roles := ["ng-eNB"], facts := [("the verification of the ShortResumeMAC-I is successful", false)], deed := "answers with an Xn-AP Retrieve UE Context Response with the UE context and its 5G AS security context", done := false }
  broken := { roles := ["ng-eNB"], facts := [("the verification of the ShortResumeMAC-I is successful", false)], deed := "answers with an Xn-AP Retrieve UE Context Response with the UE context and its 5G AS security context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotWrongTokenGetsNoContext.watch : Watch iotWrongTokenGetsNoContext where read := onOccasion "receives a Retrieve UE Context Request with a ShortResumeMAC-I" iotWrongTokenGetsNoContextCases

def iotSourceMayLookUpTheCellCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["obtains the target PCI and the target EARFCN-DL from a cell configuration database by the target Cell-ID"] }]

/-- It may find PCI and frequency of the target cell in its configuration by means of the target Cell-ID. -/
abbrev iotSourceMayLookUpTheCell : Rule (SecurityStep "receives a Retrieve UE Context Request with a ShortResumeMAC-I") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .may
  actors := ["ng-eNB"]
  applies x := x.inCase iotSourceMayLookUpTheCellCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "obtains the target PCI and the target EARFCN-DL from a cell configuration database by the target Cell-ID", done := true }
  broken := { roles := ["ng-eNB"], deed := "obtains the target PCI and the target EARFCN-DL from a cell configuration database by the target Cell-ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotSourceMayLookUpTheCell.watch : Watch iotSourceMayLookUpTheCell where read := onOccasion "receives a Retrieve UE Context Request with a ShortResumeMAC-I" iotSourceMayLookUpTheCellCases

/-! ## resumption by the User Plane CIoT 5GS Optimisation: the answer (33.501 6.16.2.3) -/

def iotTargetChecksTheAlgorithmsCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["checks whether it supports the algorithms used with the source cell"] }]

/-- The target ng-eNB checks whether it supports the algorithms of the last cell. -/
abbrev iotTargetChecksTheAlgorithms : Rule (SecurityStep "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotTargetChecksTheAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "checks whether it supports the algorithms used with the source cell", done := true }
  broken := { roles := ["ng-eNB"], deed := "checks whether it supports the algorithms used with the source cell", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotTargetChecksTheAlgorithms.watch : Watch iotTargetChecksTheAlgorithms where read := onOccasion "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB" iotTargetChecksTheAlgorithmsCases

def iotTargetFallsBackCases : List SecurityCase :=
  [{ who := ["ng-eNB"], no := ["it supports the algorithms used with the source cell"], deeds := ["sends an RRC Setup on SRB0"] },
   { who := ["ng-eNB"], so := ["it supports the algorithms used with the source cell", "it prefers other algorithms than those of the source cell"], deeds := ["sends an RRC Setup on SRB0"] }]

/-- If it does not, or if it prefers others, it sends an RRC Setup on SRB0, and a connection is established from the start. -/
abbrev iotTargetFallsBack : Rule (SecurityStep "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotTargetFallsBackCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("it supports the algorithms used with the source cell", false)], deed := "sends an RRC Setup on SRB0", done := true }
  broken := { roles := ["ng-eNB"], facts := [("it supports the algorithms used with the source cell", false)], deed := "sends an RRC Setup on SRB0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotTargetFallsBack.watch : Watch iotTargetFallsBack where read := onOccasion "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB" iotTargetFallsBackCases

def iotTargetResumesCases : List SecurityCase :=
  [{ who := ["ng-eNB"], so := ["it supports the algorithms used with the source cell"], no := ["it prefers other algorithms than those of the source cell"], deeds := ["derives new RRC and UP keys from the received KNG-RAN* with the algorithms of the source cell", "resets all PDCP COUNTs to 0", "activates the new keys in PDCP", "sends an RRC Resume on SRB1 integrity protected and ciphered in PDCP with the new RRC keys"] }]

/-- Otherwise it derives new keys from the KNG-RAN* received with these algorithms, sets the PDCP COUNTs to zero, activates the keys, and answers on SRB1 with an RRC Resume under both protections. -/
abbrev iotTargetResumes : Rule (SecurityStep "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotTargetResumesCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("it supports the algorithms used with the source cell", true), ("it prefers other algorithms than those of the source cell", false)], deed := "derives new RRC and UP keys from the received KNG-RAN* with the algorithms of the source cell", done := true }
  broken := { roles := ["ng-eNB"], facts := [("it supports the algorithms used with the source cell", true), ("it prefers other algorithms than those of the source cell", false)], deed := "derives new RRC and UP keys from the received KNG-RAN* with the algorithms of the source cell", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotTargetResumes.watch : Watch iotTargetResumes where read := onOccasion "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB" iotTargetResumesCases

def iotFallbackIsNoResumptionCases : List SecurityCase :=
  [{ who := ["ng-eNB"], no := ["it supports the algorithms used with the source cell"], deeds := ["sends an RRC Resume on SRB1 integrity protected and ciphered in PDCP with the new RRC keys"] },
   { who := ["ng-eNB"], so := ["it supports the algorithms used with the source cell", "it prefers other algorithms than those of the source cell"], deeds := ["sends an RRC Resume on SRB1 integrity protected and ciphered in PDCP with the new RRC keys"] }]

/-- An ng-eNB that falls back does not send the RRC Resume. -/
abbrev iotFallbackIsNoResumption : Rule (SecurityStep "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotFallbackIsNoResumptionCases
  demands x := x.done = false
  respected := { roles := ["ng-eNB"], facts := [("it supports the algorithms used with the source cell", false)], deed := "sends an RRC Resume on SRB1 integrity protected and ciphered in PDCP with the new RRC keys", done := false }
  broken := { roles := ["ng-eNB"], facts := [("it supports the algorithms used with the source cell", false)], deed := "sends an RRC Resume on SRB1 integrity protected and ciphered in PDCP with the new RRC keys", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotFallbackIsNoResumption.watch : Watch iotFallbackIsNoResumption where read := onOccasion "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB" iotFallbackIsNoResumptionCases

def iotUserProtectionContinuesCases : List SecurityCase :=
  [{ who := ["ng-eNB"], so := ["it can support the UP security activation status"], deeds := ["uses the UP security activations that the UE used at the last source cell"] }]

/-- The protection of user data stays as it was in the last cell, if the target ng-eNB can support that. -/
abbrev iotUserProtectionContinues : Rule (SecurityStep "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotUserProtectionContinuesCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("it can support the UP security activation status", true)], deed := "uses the UP security activations that the UE used at the last source cell", done := true }
  broken := { roles := ["ng-eNB"], facts := [("it can support the UP security activation status", true)], deed := "uses the UP security activations that the UE used at the last source cell", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotUserProtectionContinues.watch : Watch iotUserProtectionContinues where read := onOccasion "has the context of a UE that resumes in CM-IDLE with suspend, as the target ng-eNB" iotUserProtectionContinuesCases

def iotUeChecksTheResumeCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["decrypts the message with the KRRCenc from the new KNG-RAN*", "verifies the PDCP MAC-I with the KRRCint from the new KNG-RAN*"] }]

/-- The UE decrypts and verifies the RRC Resume with the keys from the new KNG-RAN*. -/
abbrev iotUeChecksTheResume : Rule (SecurityStep "receives an RRC Resume of an ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase iotUeChecksTheResumeCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "decrypts the message with the KRRCenc from the new KNG-RAN*", done := true }
  broken := { roles := ["UE"], deed := "decrypts the message with the KRRCenc from the new KNG-RAN*", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotUeChecksTheResume.watch : Watch iotUeChecksTheResume where read := onOccasion "receives an RRC Resume of an ng-eNB" iotUeChecksTheResumeCases

def iotUeCompletesTheResumeCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the verification of the message is successful"], deeds := ["deletes the old KRRCint", "saves the new KRRCint and KRRCenc, and the new KUPenc and KUPint if derived, in its current AS security context", "sends the RRC Resume Complete on SRB1 integrity protected and ciphered with the new KRRCint and KRRCenc", "protects user data as the UP security activation status says"] }]

/-- If it is genuine, the new keys take the place of the old KRRCint in its context, and the completion and user data are protected with them, user data as its activation status says. -/
abbrev iotUeCompletesTheResume : Rule (SecurityStep "receives an RRC Resume of an ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase iotUeCompletesTheResumeCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the verification of the message is successful", true)], deed := "deletes the old KRRCint", done := true }
  broken := { roles := ["UE"], facts := [("the verification of the message is successful", true)], deed := "deletes the old KRRCint", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotUeCompletesTheResume.watch : Watch iotUeCompletesTheResume where read := onOccasion "receives an RRC Resume of an ng-eNB" iotUeCompletesTheResumeCases

def forgedIotResumeIsNotCompletedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the verification of the message is successful"], deeds := ["deletes the old KRRCint", "sends the RRC Resume Complete on SRB1 integrity protected and ciphered with the new KRRCint and KRRCenc"] }]

/-- If it is not, none of this happens. -/
abbrev forgedIotResumeIsNotCompleted : Rule (SecurityStep "receives an RRC Resume of an ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forgedIotResumeIsNotCompletedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the verification of the message is successful", false)], deed := "deletes the old KRRCint", done := false }
  broken := { roles := ["UE"], facts := [("the verification of the message is successful", false)], deed := "deletes the old KRRCint", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgedIotResumeIsNotCompleted.watch : Watch forgedIotResumeIsNotCompleted where read := onOccasion "receives an RRC Resume of an ng-eNB" forgedIotResumeIsNotCompletedCases

def iotRejectDropsTheNewKeysCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["deletes the new KNG-RAN* and the new RRC and UP keys", "keeps the current KRRCint and the KgNB or NH in its AS context", "starts the next resume with the AS security context that it had when it was suspended"] }]

/-- The UE deletes all the keys of this attempt, and keeps what it had since the suspension: the next attempt, at any ng-eNB, starts from the same KgNB or NH. -/
abbrev iotRejectDropsTheNewKeys : Rule (SecurityStep "receives an RRC Reject in answer to its RRC Resume Request in CM-IDLE with suspend") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase iotRejectDropsTheNewKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "deletes the new KNG-RAN* and the new RRC and UP keys", done := true }
  broken := { roles := ["UE"], deed := "deletes the new KNG-RAN* and the new RRC and UP keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotRejectDropsTheNewKeys.watch : Watch iotRejectDropsTheNewKeys where read := onOccasion "receives an RRC Reject in answer to its RRC Resume Request in CM-IDLE with suspend" iotRejectDropsTheNewKeysCases

def iotResumeReachesTheAmfCases : List SecurityCase :=
  [{ who := ["ng-eNB"], no := ["it is the ng-eNB that suspended the UE"], deeds := ["performs the Path Switch procedure with the AMF"] },
   { who := ["ng-eNB"], so := ["it is the ng-eNB that suspended the UE"], deeds := ["sends the AMF an N2 Resume Request"] }]

/-- Another ng-eNB than the one of the suspension runs the Path Switch with the AMF; the same one sends an N2 Resume Request. -/
abbrev iotResumeReachesTheAmf : Rule (SecurityStep "has resumed a UE with success as the target ng-eNB") where
  sources := [⟨"33.501", "6.16.2.3"⟩, ⟨"33.501", "6.16.2.4"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase iotResumeReachesTheAmfCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("it is the ng-eNB that suspended the UE", false)], deed := "performs the Path Switch procedure with the AMF", done := true }
  broken := { roles := ["ng-eNB"], facts := [("it is the ng-eNB that suspended the UE", false)], deed := "performs the Path Switch procedure with the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotResumeReachesTheAmf.watch : Watch iotResumeReachesTheAmf where read := onOccasion "has resumed a UE with success as the target ng-eNB" iotResumeReachesTheAmfCases

def iotPathSwitchIsVerifiedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["verifies the UE security capabilities as in 6.7.3.1"] },
   { who := ["SMF"], deeds := ["verifies the UP security policy of the UE as in 6.6.1"] }]

/-- The AMF verifies the capabilities of the UE, and the SMF its policy for user data. -/
abbrev iotPathSwitchIsVerified : Rule (SecurityStep "takes part in the Path Switch procedure after a resume in CM-IDLE with suspend") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.inCase iotPathSwitchIsVerifiedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "verifies the UE security capabilities as in 6.7.3.1", done := true }
  broken := { roles := ["AMF"], deed := "verifies the UE security capabilities as in 6.7.3.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iotPathSwitchIsVerified.watch : Watch iotPathSwitchIsVerified where read := onOccasion "takes part in the Path Switch procedure after a resume in CM-IDLE with suspend" iotPathSwitchIsVerifiedCases

def earlyDataAreCipheredCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it has uplink user data"], deeds := ["encrypts the uplink data with the new KUPenc as the UP security activations say before it transmits the RRC Resume Request", "sends the encrypted uplink data with the RRC Resume Request"] },
   { who := ["ng-eNB"], so := ["there are uplink user data"], deeds := ["deciphers the uplink data with the new KUPenc as the UP security activations say after it has retrieved the UE context"] },
   { who := ["UE", "ng-eNB"], so := ["downlink data come with the RRC Release or the RRC Resume"], deeds := ["uses the same KUPenc and UP security activation for the downlink data"] }]

/-- The UE encrypts early uplink data with the new KUPenc before it sends its request, and sends them with it. The target ng-eNB deciphers them once it has the context. Downlink data that come with the release or the resumption use the same key and the same activation. -/
abbrev earlyDataAreCiphered : Rule (SecurityStep "sends or receives user data by EDT or PUR with a resume") where
  sources := [⟨"33.501", "6.16.2.3"⟩]
  strength := .must
  actors := ["UE", "ng-eNB"]
  applies x := x.inCase earlyDataAreCipheredCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it has uplink user data", true)], deed := "encrypts the uplink data with the new KUPenc as the UP security activations say before it transmits the RRC Resume Request", done := true }
  broken := { roles := ["UE"], facts := [("it has uplink user data", true)], deed := "encrypts the uplink data with the new KUPenc as the UP security activations say before it transmits the RRC Resume Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyDataAreCiphered.watch : Watch earlyDataAreCiphered where read := onOccasion "sends or receives user data by EDT or PUR with a resume" earlyDataAreCipheredCases

/-! ## resumption at the same ng-eNB, non-IP data, and redirection to EPS (33.501 6.16.2.4 to 6.16.4) -/

def sameNodeStillRenewsTheKeyCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["performs the roles of both the source and the target ng-eNB", "derives a new KNG-RAN*"] }]

/-- One ng-eNB can play both parts. It derives a new KNG-RAN* all the same, even for the cell of the suspension. -/
abbrev sameNodeStillRenewsTheKey : Rule (SecurityStep "resumes a UE that it suspended itself") where
  sources := [⟨"33.501", "6.16.2.4"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase sameNodeStillRenewsTheKeyCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "performs the roles of both the source and the target ng-eNB", done := true }
  broken := { roles := ["ng-eNB"], deed := "performs the roles of both the source and the target ng-eNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameNodeStillRenewsTheKey.watch : Watch sameNodeStillRenewsTheKey where read := onOccasion "resumes a UE that it suspended itself" sameNodeStillRenewsTheKeyCases

def receivedPairMayServeLaterCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["uses the pair in the next suspend and resume", "uses the pair in an Xn handover"] }]

/-- The pair may serve at the next suspension and resumption, or at an Xn handover. -/
abbrev receivedPairMayServeLater : Rule (SecurityStep "has an {NH, NCC} pair from an N2 Resume Response") where
  sources := [⟨"33.501", "6.16.2.4"⟩]
  strength := .may
  actors := ["ng-eNB"]
  applies x := x.inCase receivedPairMayServeLaterCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "uses the pair in the next suspend and resume", done := true }
  broken := { roles := ["ng-eNB"], deed := "uses the pair in the next suspend and resume", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedPairMayServeLater.watch : Watch receivedPairMayServeLater where read := onOccasion "has an {NH, NCC} pair from an N2 Resume Response" receivedPairMayServeLaterCases

def niddUsesTlsCases : List SecurityCase :=
  [{ who := ["NEF"], deeds := ["protects the NIDD interfaces by TLS as in 12"] }]

/-- The interfaces for non-IP data are exposed by the NEF, and protected by TLS as clause 12 has it. -/
abbrev niddUsesTls : Rule (SecurityStep "exposes its NIDD API") where
  sources := [⟨"33.501", "6.16.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase niddUsesTlsCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "protects the NIDD interfaces by TLS as in 12", done := true }
  broken := { roles := ["NEF"], deed := "protects the NIDD interfaces by TLS as in 12", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def niddUsesTls.watch : Watch niddUsesTls where read := onOccasion "exposes its NIDD API" niddUsesTlsCases

def amfMayRedirectToEpsCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["NAS security is established between the AMF and the UE"], deeds := ["sends a Registration Reject with the cause that the UE shall not use 5GC"] }]

/-- Once NAS security is established, the AMF may send the UE to the EPC by a cause in its Registration Reject. -/
abbrev amfMayRedirectToEps : Rule (SecurityStep "has a UE that registers and is to use the EPC") where
  sources := [⟨"33.501", "6.16.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayRedirectToEpsCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("NAS security is established between the AMF and the UE", true)], deed := "sends a Registration Reject with the cause that the UE shall not use 5GC", done := true }
  broken := { roles := ["AMF"], facts := [("NAS security is established between the AMF and the UE", true)], deed := "sends a Registration Reject with the cause that the UE shall not use 5GC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayRedirectToEps.watch : Watch amfMayRedirectToEps where read := onOccasion "has a UE that registers and is to use the EPC" amfMayRedirectToEpsCases

def redirectionNeedsNasSecurityCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["NAS security is established between the AMF and the UE", "it is an unauthenticated emergency call"], deeds := ["sends a Registration Reject with the cause that the UE shall not use 5GC"] }]

/-- Before that it does not, unauthenticated emergency calls left aside. -/
abbrev redirectionNeedsNasSecurity : Rule (SecurityStep "has a UE that registers and is to use the EPC") where
  sources := [⟨"33.501", "6.16.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase redirectionNeedsNasSecurityCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("NAS security is established between the AMF and the UE", false), ("it is an unauthenticated emergency call", false)], deed := "sends a Registration Reject with the cause that the UE shall not use 5GC", done := false }
  broken := { roles := ["AMF"], facts := [("NAS security is established between the AMF and the UE", false), ("it is an unauthenticated emergency call", false)], deed := "sends a Registration Reject with the cause that the UE shall not use 5GC", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionNeedsNasSecurity.watch : Watch redirectionNeedsNasSecurity where read := onOccasion "has a UE that registers and is to use the EPC" redirectionNeedsNasSecurityCases

def forgedRedirectionIsIgnoredCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the message is integrity protected", "it is an unauthenticated emergency call"], deeds := ["acts upon the Registration Reject"] },
   { who := ["UE"], so := ["the message is integrity protected"], no := ["the integrity of the message is verified with success", "it is an unauthenticated emergency call"], deeds := ["acts upon the Registration Reject"] }]

/-- The UE does not act on such a reject that comes without integrity protection or whose integrity is wrong. -/
abbrev forgedRedirectionIsIgnored : Rule (SecurityStep "receives a Registration Reject with the cause that it shall not use 5GC") where
  sources := [⟨"33.501", "6.16.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forgedRedirectionIsIgnoredCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the message is integrity protected", false), ("it is an unauthenticated emergency call", false)], deed := "acts upon the Registration Reject", done := false }
  broken := { roles := ["UE"], facts := [("the message is integrity protected", false), ("it is an unauthenticated emergency call", false)], deed := "acts upon the Registration Reject", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgedRedirectionIsIgnored.watch : Watch forgedRedirectionIsIgnored where read := onOccasion "receives a Registration Reject with the cause that it shall not use 5GC" forgedRedirectionIsIgnoredCases

end FiveG.Security
