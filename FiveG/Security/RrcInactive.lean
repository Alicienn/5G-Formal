import FiveG.Security.Packets

/-! The AS security context of a UE in RRC_INACTIVE: suspension, resume, and the update of the notification area (33.501 6.8.2).
"The source" is the node that suspended the UE, "the new node" the one that the UE comes back to; one node can be both. "The release" is the RRCRelease with suspendConfig. "The token" is the ResumeMAC-I or shortResumeMAC-I.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## suspension (33.501 6.8.2.1.1 and 6.8.2.1.2) -/

def inactiveUeKeepsItsContextCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], deeds := ["stores the UE 5G AS security context"] },
   { who := ["UE", "NG-RAN"], so := ["the UE resumes or starts a RAN-based notification area update"], deeds := ["reactivates the stored AS security context"] }]

/-- The UE and its last serving node keep the AS security context. It is used again when the UE goes back to RRC_CONNECTED or updates its notification area. -/
abbrev inactiveUeKeepsItsContext : Rule (SecurityStep "is in RRC_INACTIVE, or is the last serving node of such a UE") where
  sources := [⟨"33.501", "6.8.2.1.1"⟩, ⟨"33.501", "6.8.2.2.1"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase inactiveUeKeepsItsContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "stores the UE 5G AS security context", done := true }
  broken := { roles := ["UE"], deed := "stores the UE 5G AS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveUeKeepsItsContext.watch : Watch inactiveUeKeepsItsContext where read := onProtectedOccasion "is in RRC_INACTIVE, or is the last serving node of such a UE" inactiveUeKeepsItsContextCases

def ngEnbSupportsInactiveCases : List SecurityCase :=
  [{ who := ["ng-eNB"], so := ["it is connected to the 5GC"], deeds := ["supports the security handling of 6.8.2.1 at RRC state transitions", "supports the key handling of 6.8.2.2 during mobility in RRC_INACTIVE"] }]

/-- An ng-eNB connected to the 5GC supports the same security at the changes of the RRC state, and the same handling of keys for a UE that moves in RRC_INACTIVE. -/
abbrev ngEnbSupportsInactive : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "6.8.2.1.1"⟩, ⟨"33.501", "6.8.2.2.1"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase ngEnbSupportsInactiveCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("it is connected to the 5GC", true)], deed := "supports the security handling of 6.8.2.1 at RRC state transitions", done := true }
  broken := { roles := ["ng-eNB"], facts := [("it is connected to the 5GC", true)], deed := "supports the security handling of 6.8.2.1 at RRC state transitions", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbSupportsInactive.watch : Watch ngEnbSupportsInactive where read := onProtectedOccasion "declares what it supports" ngEnbSupportsInactiveCases

def ueMayComeBackAnywhereCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["does so at its last serving node", "does so at a different node"] }]

/-- The UE may do so at the node that suspended it or at another one. -/
abbrev ueMayComeBackAnywhere : Rule (SecurityStep "wants to resume or to update its notification area") where
  sources := [⟨"33.501", "6.8.2.1.1"⟩, ⟨"33.501", "6.8.2.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayComeBackAnywhereCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "does so at its last serving node", done := true }
  broken := { roles := ["UE"], deed := "does so at its last serving node", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayComeBackAnywhere.watch : Watch ueMayComeBackAnywhere where read := onProtectedOccasion "wants to resume or to update its notification area" ueMayComeBackAnywhereCases

def releaseIsProtectedAndCompleteCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["sends the RRCRelease with suspendConfig ciphered and integrity protected in PDCP with the current AS security context", "includes a fresh I-RNTI", "gives the I-RNTI a UE part that differs from that of the previous suspend", "includes an NCC"] },
   { who := ["NG-RAN"], so := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["includes the NCC of the unused pair"] },
   { who := ["NG-RAN"], no := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["includes the NCC of the current KgNB"] }]

/-- The node sends the release, ciphered and with its integrity protected in PDCP by the current AS security context. It holds a fresh I-RNTI, whose part that names the UE is not that of the suspension before, and an NCC: that of the unused pair of NCC and NH if there is one, that of the present KgNB if not. -/
abbrev releaseIsProtectedAndComplete : Rule (SecurityStep "suspends a UE to RRC_INACTIVE") where
  sources := [⟨"33.501", "6.8.2.1.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase releaseIsProtectedAndCompleteCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "sends the RRCRelease with suspendConfig ciphered and integrity protected in PDCP with the current AS security context", done := true }
  broken := { roles := ["NG-RAN"], deed := "sends the RRCRelease with suspendConfig ciphered and integrity protected in PDCP with the current AS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIsProtectedAndComplete.watch : Watch releaseIsProtectedAndComplete where read := onProtectedOccasion "suspends a UE to RRC_INACTIVE" releaseIsProtectedAndCompleteCases

def suspendingNodeSortsItsKeysCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["deletes KRRCenc, KUPenc and KUPint after the release", "keeps KRRCint", "stores the I-RNTI with the UE context and the remainder of the AS security context"] },
   { who := ["NG-RAN"], so := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["saves the unused pair in the AS security context", "deletes the current KgNB"] },
   { who := ["NG-RAN"], no := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["keeps the current KgNB and its NCC"] }]

/-- After that, the node deletes KRRCenc, KUPenc and KUPint and keeps KRRCint. If it sent the NCC of an unused pair, it saves the pair in the context and deletes KgNB; if not, it keeps KgNB and its NCC. It stores the I-RNTI with the context of the UE and what is left of its AS security context. -/
abbrev suspendingNodeSortsItsKeys : Rule (SecurityStep "suspends a UE to RRC_INACTIVE") where
  sources := [⟨"33.501", "6.8.2.1.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase suspendingNodeSortsItsKeysCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "deletes KRRCenc, KUPenc and KUPint after the release", done := true }
  broken := { roles := ["NG-RAN"], deed := "deletes KRRCenc, KUPenc and KUPint after the release", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendingNodeSortsItsKeys.watch : Watch suspendingNodeSortsItsKeys where read := onProtectedOccasion "suspends a UE to RRC_INACTIVE" suspendingNodeSortsItsKeysCases

def suspendingNodeKeepsWhatItNeedsCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["deletes KRRCint"] },
   { who := ["NG-RAN"], no := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["deletes the current KgNB"] }]

/-- KRRCint is not deleted, nor KgNB when its own NCC was sent. -/
abbrev suspendingNodeKeepsWhatItNeeds : Rule (SecurityStep "suspends a UE to RRC_INACTIVE") where
  sources := [⟨"33.501", "6.8.2.1.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase suspendingNodeKeepsWhatItNeedsCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], deed := "deletes KRRCint", done := false }
  broken := { roles := ["NG-RAN"], deed := "deletes KRRCint", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendingNodeKeepsWhatItNeeds.watch : Watch suspendingNodeKeepsWhatItNeeds where read := onProtectedOccasion "suspends a UE to RRC_INACTIVE" suspendingNodeKeepsWhatItNeedsCases

def suspendedUeSortsItsKeysCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["verifies the integrity of the message by its PDCP MAC-I"] },
   { who := ["UE"], so := ["the integrity of the message is correct"], deeds := ["saves the received NCC as stored NCC with its context", "deletes KRRCenc, KUPenc and KUPint", "keeps KRRCint", "stores the I-RNTI with its context and the remainder of the AS security context"] },
   { who := ["UE"], so := ["the integrity of the message is correct", "the stored NCC differs from the NCC of the current KgNB"], deeds := ["deletes the current KgNB"] },
   { who := ["UE"], so := ["the integrity of the message is correct"], no := ["the stored NCC differs from the NCC of the current KgNB"], deeds := ["keeps the current KgNB"] }]

/-- The UE checks the MAC-I of the release. If it is right, it stores the NCC received, deletes KRRCenc, KUPenc and KUPint and keeps KRRCint. It deletes KgNB if the NCC stored is another than that of this KgNB, and keeps it if they are equal. It stores the I-RNTI with its context for the next change of state. -/
abbrev suspendedUeSortsItsKeys : Rule (SecurityStep "receives an RRCRelease with suspendConfig") where
  sources := [⟨"33.501", "6.8.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase suspendedUeSortsItsKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "verifies the integrity of the message by its PDCP MAC-I", done := true }
  broken := { roles := ["UE"], deed := "verifies the integrity of the message by its PDCP MAC-I", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedUeSortsItsKeys.watch : Watch suspendedUeSortsItsKeys where read := onProtectedOccasion "receives an RRCRelease with suspendConfig" suspendedUeSortsItsKeysCases

def suspendedUeKeepsWhatItNeedsCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the integrity of the message is correct"], deeds := ["deletes KRRCint"] },
   { who := ["UE"], so := ["the integrity of the message is correct"], no := ["the stored NCC differs from the NCC of the current KgNB"], deeds := ["deletes the current KgNB"] },
   { who := ["UE"], no := ["the integrity of the message is correct"], deeds := ["saves the received NCC as stored NCC with its context"] }]

/-- The UE deletes neither KRRCint, nor KgNB when the two NCC are equal. If the check fails, it does not store the NCC. -/
abbrev suspendedUeKeepsWhatItNeeds : Rule (SecurityStep "receives an RRCRelease with suspendConfig") where
  sources := [⟨"33.501", "6.8.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase suspendedUeKeepsWhatItNeedsCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the integrity of the message is correct", true)], deed := "deletes KRRCint", done := false }
  broken := { roles := ["UE"], facts := [("the integrity of the message is correct", true)], deed := "deletes KRRCint", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedUeKeepsWhatItNeeds.watch : Watch suspendedUeKeepsWhatItNeeds where read := onProtectedOccasion "receives an RRCRelease with suspendConfig" suspendedUeKeepsWhatItNeedsCases

/-! ## resume (33.501 6.8.2.1.3) -/

def resumeRequestNamesAndProvesCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends it on SRB0", "includes the I-RNTI received from the source in the RRCRelease with suspendConfig", "includes a ResumeMAC-I or shortResumeMAC-I"] }]

/-- The UE sends the request on SRB0. It holds the I-RNTI that the source gave in the release, and the token. -/
abbrev resumeRequestNamesAndProves : Rule (SecurityStep "sends an RRCResumeRequest") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resumeRequestNamesAndProvesCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends it on SRB0", done := true }
  broken := { roles := ["UE"], deed := "sends it on SRB0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeRequestNamesAndProves.watch : Watch resumeRequestNamesAndProves where read := onProtectedOccasion "sends an RRCResumeRequest" resumeRequestNamesAndProvesCases

def resumeRequestHasNoMacCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["protects the integrity of the RRCResumeRequest in PDCP"] }]

/-- The message itself has no integrity protection. -/
abbrev resumeRequestHasNoMac : Rule (SecurityStep "sends an RRCResumeRequest") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resumeRequestHasNoMacCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "protects the integrity of the RRCResumeRequest in PDCP", done := false }
  broken := { roles := ["UE"], deed := "protects the integrity of the RRCResumeRequest in PDCP", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeRequestHasNoMac.watch : Watch resumeRequestHasNoMac where read := onProtectedOccasion "sends an RRCResumeRequest" resumeRequestHasNoMacCases

def resumeTokenHasItsInputsCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], deeds := ["uses the integrity algorithm of the stored AS security context", "sets KEY to the current KRRCint", "sets all the bits of BEARER to 1", "sets DIRECTION to 1", "sets all the bits of COUNT to 1", "sets MESSAGE to the VarResumeMAC-Input or VarShortInactiveMAC-Input with source PCI, target Cell-ID and source C-RNTI", "makes a token of 16 bits"] }]

/-- The UE, to send it, and the source, to check it, calculate the token of 16 bits with the integrity algorithm of the stored context and the present KRRCint as KEY. BEARER, DIRECTION and COUNT have all their bits at 1. MESSAGE is the VarResumeMAC-Input or VarShortInactiveMAC-Input of 38.331 or 36.331, made of the PCI and the C-RNTI of the source and of the identity of the target cell. -/
abbrev resumeTokenHasItsInputs : Rule (SecurityStep "calculates a ResumeMAC-I or shortResumeMAC-I") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase resumeTokenHasItsInputsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the integrity algorithm of the stored AS security context", done := true }
  broken := { roles := ["UE"], deed := "uses the integrity algorithm of the stored AS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeTokenHasItsInputs.watch : Watch resumeTokenHasItsInputs where read := onProtectedOccasion "calculates a ResumeMAC-I or shortResumeMAC-I" resumeTokenHasItsInputsCases

def resumingUeDerivesKeysCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives KNG-RAN* from the target PCI, the target ARFCN-DL or EARFCN-DL and KgNB or NH", "derives KRRCint and KRRCenc from the new KNG-RAN*", "protects the RRC messages that follow other than RRCReject with the new keys"] }]

/-- The UE derives KNG-RAN* from the PCI and the frequency of the target and from KgNB or NH, by a horizontal or a vertical derivation as 6.9.2.1.1 defines; then KRRCint and KRRCenc from it. They protect every RRC message after the request but RRCReject. -/
abbrev resumingUeDerivesKeys : Rule (SecurityStep "prepares the keys for what follows its RRCResumeRequest") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resumingUeDerivesKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KNG-RAN* from the target PCI, the target ARFCN-DL or EARFCN-DL and KgNB or NH", done := true }
  broken := { roles := ["UE"], deed := "derives KNG-RAN* from the target PCI, the target ARFCN-DL or EARFCN-DL and KgNB or NH", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumingUeDerivesKeys.watch : Watch resumingUeDerivesKeys where read := onProtectedOccasion "prepares the keys for what follows its RRCResumeRequest" resumingUeDerivesKeysCases

def resumingUeMayDeriveUserKeysCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives KUPenc from the new KNG-RAN*", "derives KUPint from the new KNG-RAN*"] }]

/-- It may derive KUPenc and KUPint from it at the same time. -/
abbrev resumingUeMayDeriveUserKeys : Rule (SecurityStep "prepares the keys for what follows its RRCResumeRequest") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase resumingUeMayDeriveUserKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KUPenc from the new KNG-RAN*", done := true }
  broken := { roles := ["UE"], deed := "derives KUPenc from the new KNG-RAN*", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumingUeMayDeriveUserKeys.watch : Watch resumingUeMayDeriveUserKeys where read := onProtectedOccasion "prepares the keys for what follows its RRCResumeRequest" resumingUeMayDeriveUserKeysCases

def newNodeAsksTheSourceCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["extracts the I-RNTI"] },
   { who := ["NG-RAN"], so := ["the source is another node"], deeds := ["sends the source a RETRIEVE UE CONTEXT REQUEST", "gives it the I-RNTI, the ResumeMAC-I or shortResumeMAC-I and the target Cell-ID"] }]

/-- The new node takes the I-RNTI from the request. If the I-RNTI points to another node, it asks that one for the context with a RETRIEVE UE CONTEXT REQUEST, which holds the I-RNTI, the token and the identity of the target cell. -/
abbrev newNodeAsksTheSource : Rule (SecurityStep "receives an RRCResumeRequest") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase newNodeAsksTheSourceCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "extracts the I-RNTI", done := true }
  broken := { roles := ["NG-RAN"], deed := "extracts the I-RNTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNodeAsksTheSource.watch : Watch newNodeAsksTheSource where read := onProtectedOccasion "receives an RRCResumeRequest" newNodeAsksTheSourceCases

def oneNodeCanBeBothCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["performs the roles of both the source and the target node"] }]

/-- It then does what the source does and what the new node does. -/
abbrev oneNodeCanBeBoth : Rule (SecurityStep "is both the last serving node and the node that the UE comes back to") where
  sources := [⟨"33.501", "6.8.2.1.4"⟩, ⟨"33.501", "6.8.2.2.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase oneNodeCanBeBothCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "performs the roles of both the source and the target node", done := true }
  broken := { roles := ["NG-RAN"], deed := "performs the roles of both the source and the target node", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneNodeCanBeBoth.watch : Watch oneNodeCanBeBoth where read := onProtectedOccasion "is both the last serving node and the node that the UE comes back to" oneNodeCanBeBothCases

def sourceVerifiesTheTokenCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["retrieves the stored UE context by the I-RNTI", "verifies the token with the current KRRCint of the stored context"] },
   { who := ["NG-RAN"], so := ["the token is verified successfully", "it has a fresh and unused pair of {NCC, NH}"], deeds := ["calculates KNG-RAN* by a vertical derivation from NH with the target PCI and frequency"] },
   { who := ["NG-RAN"], so := ["the token is verified successfully"], no := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["calculates KNG-RAN* by a horizontal derivation from KgNB with the target PCI and frequency"] },
   { who := ["NG-RAN"], so := ["the token is verified successfully"], no := ["it decides not to relocate the context in a notification area update"], deeds := ["responds with a RETRIEVE UE CONTEXT RESPONSE with the UE context and its AS security context"] }]

/-- The source finds the context by the I-RNTI and checks the token with the KRRCint of this context. If it is right, the source derives KNG-RAN* for the target cell, vertically from NH if it has an unused pair of NCC and NH and horizontally from KgNB if not, and answers with a RETRIEVE UE CONTEXT RESPONSE that holds the context, unless it keeps the context in an update of the notification area. -/
abbrev sourceVerifiesTheToken : Rule (SecurityStep "receives a RETRIEVE UE CONTEXT REQUEST") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase sourceVerifiesTheTokenCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "retrieves the stored UE context by the I-RNTI", done := true }
  broken := { roles := ["NG-RAN"], deed := "retrieves the stored UE context by the I-RNTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceVerifiesTheToken.watch : Watch sourceVerifiesTheToken where read := onProtectedOccasion "receives a RETRIEVE UE CONTEXT REQUEST" sourceVerifiesTheTokenCases

def sourceGivesNothingUnverifiedCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["the token is verified successfully"], deeds := ["responds with a RETRIEVE UE CONTEXT RESPONSE with the UE context and its AS security context"] }]

/-- If the token is wrong, the source does not give the context. -/
abbrev sourceGivesNothingUnverified : Rule (SecurityStep "receives a RETRIEVE UE CONTEXT REQUEST") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase sourceGivesNothingUnverifiedCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("the token is verified successfully", false)], deed := "responds with a RETRIEVE UE CONTEXT RESPONSE with the UE context and its AS security context", done := false }
  broken := { roles := ["NG-RAN"], facts := [("the token is verified successfully", false)], deed := "responds with a RETRIEVE UE CONTEXT RESPONSE with the UE context and its AS security context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceGivesNothingUnverified.watch : Watch sourceGivesNothingUnverified where read := onProtectedOccasion "receives a RETRIEVE UE CONTEXT REQUEST" sourceGivesNothingUnverifiedCases

def sourceMayLookUpTheCellCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["obtains the target PCI and frequency from a cell configuration database by the target Cell-ID"] }]

/-- It can find the PCI and the frequency of the target in a database of cells, by the cell identity that it was given. -/
abbrev sourceMayLookUpTheCell : Rule (SecurityStep "receives a RETRIEVE UE CONTEXT REQUEST") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .may
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase sourceMayLookUpTheCellCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "obtains the target PCI and frequency from a cell configuration database by the target Cell-ID", done := true }
  broken := { roles := ["NG-RAN"], deed := "obtains the target PCI and frequency from a cell configuration database by the target Cell-ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceMayLookUpTheCell.watch : Watch sourceMayLookUpTheCell where read := onProtectedOccasion "receives a RETRIEVE UE CONTEXT REQUEST" sourceMayLookUpTheCellCases

def sourceGivesTheKeyAndItsContextCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["includes the newly derived KNG-RAN* and its NCC", "includes the UP security policy", "includes the UP security activation status with the PDU session IDs"] }]

/-- Besides the capabilities and the algorithms, the context holds the new KNG-RAN*, the NCC that goes with it, the UP security policy, and whether user plane security is active, with the identities of the PDU sessions concerned. -/
abbrev sourceGivesTheKeyAndItsContext : Rule (SecurityStep "answers a RETRIEVE UE CONTEXT REQUEST with the context of a UE") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase sourceGivesTheKeyAndItsContextCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "includes the newly derived KNG-RAN* and its NCC", done := true }
  broken := { roles := ["NG-RAN"], deed := "includes the newly derived KNG-RAN* and its NCC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceGivesTheKeyAndItsContext.watch : Watch sourceGivesTheKeyAndItsContext where read := onProtectedOccasion "answers a RETRIEVE UE CONTEXT REQUEST with the context of a UE" sourceGivesTheKeyAndItsContextCases

def newNodeResumesTheUeCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it supports the algorithms of the source", "it chooses the algorithms of the source"], deeds := ["derives new AS keys with the algorithms of the source from the received KNG-RAN*", "resets all PDCP COUNTs to 0", "activates the new keys in the PDCP layer"] },
   { who := ["NG-RAN"], so := ["it supports the algorithms of the source", "it chooses the algorithms of the source", "it can support the UP security activation status"], no := ["it sends the UE directly back to RRC_INACTIVE"], deeds := ["uses the UP security activations of the last source cell", "sends an RRCResume message", "sends the RRCResume message on SRB1 ciphered and integrity protected with the new RRC keys"] }]

/-- When it supports the algorithms of the source and chooses them, the new node derives the keys of RRC and of user data from the KNG-RAN* received, for these algorithms. It sets all the PDCP COUNTs to 0 and activates the keys in PDCP. If it can also keep the state of the user plane security of the source, and keeps the UE connected, it applies this state and answers with an RRCResume on SRB1, ciphered and with its integrity protected by the new RRC keys. -/
abbrev newNodeResumesTheUe : Rule (SecurityStep "has the context of a UE that resumes or updates its notification area, as the new node") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩, ⟨"33.501", "6.7.3.4"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase newNodeResumesTheUeCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", true), ("it chooses the algorithms of the source", true)], deed := "derives new AS keys with the algorithms of the source from the received KNG-RAN*", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", true), ("it chooses the algorithms of the source", true)], deed := "derives new AS keys with the algorithms of the source from the received KNG-RAN*", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNodeResumesTheUe.watch : Watch newNodeResumesTheUe where read := onProtectedOccasion "has the context of a UE that resumes or updates its notification area, as the new node" newNodeResumesTheUeCases

def newNodeFallsBackForUserPlaneCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it supports the algorithms of the source", "it chooses the algorithms of the source"], no := ["it can support the UP security activation status"], deeds := ["sends an RRCSetup message to establish a new RRC connection"] }]

/-- If it cannot keep this state, it answers with an RRCSetup, which establishes a new RRC connection. -/
abbrev newNodeFallsBackForUserPlane : Rule (SecurityStep "has the context of a UE that resumes or updates its notification area, as the new node") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase newNodeFallsBackForUserPlaneCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", true), ("it chooses the algorithms of the source", true), ("it can support the UP security activation status", false)], deed := "sends an RRCSetup message to establish a new RRC connection", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", true), ("it chooses the algorithms of the source", true), ("it can support the UP security activation status", false)], deed := "sends an RRCSetup message to establish a new RRC connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNodeFallsBackForUserPlane.watch : Watch newNodeFallsBackForUserPlane where read := onProtectedOccasion "has the context of a UE that resumes or updates its notification area, as the new node" newNodeFallsBackForUserPlaneCases

def newNodeDoesNotSetUpWithoutCauseCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it supports the algorithms of the source", "it chooses the algorithms of the source", "it can support the UP security activation status"], deeds := ["sends an RRCSetup message on SRB0", "sends an RRCSetup message to establish a new RRC connection"] }]

/-- When nothing of this stands in the way, the UE is not sent back to an RRCSetup. -/
abbrev newNodeDoesNotSetUpWithoutCause : Rule (SecurityStep "has the context of a UE that resumes or updates its notification area, as the new node") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩, ⟨"33.501", "6.7.3.4"⟩, ⟨"33.501", "6.8.2.2.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase newNodeDoesNotSetUpWithoutCauseCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", true), ("it chooses the algorithms of the source", true), ("it can support the UP security activation status", true)], deed := "sends an RRCSetup message on SRB0", done := false }
  broken := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", true), ("it chooses the algorithms of the source", true), ("it can support the UP security activation status", true)], deed := "sends an RRCSetup message on SRB0", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNodeDoesNotSetUpWithoutCause.watch : Watch newNodeDoesNotSetUpWithoutCause where read := onProtectedOccasion "has the context of a UE that resumes or updates its notification area, as the new node" newNodeDoesNotSetUpWithoutCauseCases

def resumedUeUsesTheNewKeysCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["decrypts it with the KRRCenc from the new KNG-RAN*", "verifies its PDCP MAC-I with the KRRCint from the new KNG-RAN*"] },
   { who := ["UE"], so := ["the verification of the RRCResume is successful"], deeds := ["deletes the old KRRCint", "saves the new KRRCint and KRRCenc, and the new KUPenc and KUPint if derived, in its current AS security context", "sends the RRCResumeComplete on SRB1 ciphered and integrity protected with the new KRRCint and KRRCenc", "uses the UP security activations of before RRC_INACTIVE"] }]

/-- The UE deciphers the RRCResume with the KRRCenc, and checks its MAC-I with the KRRCint, that come from the new KNG-RAN*. If it is right, the UE deletes the old KRRCint and saves the new keys in its context; it sends an RRCResumeComplete on SRB1, ciphered and with its integrity protected by the new keys, and applies the state of user plane security from before the suspension. -/
abbrev resumedUeUsesTheNewKeys : Rule (SecurityStep "receives an RRCResume") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resumedUeUsesTheNewKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "decrypts it with the KRRCenc from the new KNG-RAN*", done := true }
  broken := { roles := ["UE"], deed := "decrypts it with the KRRCenc from the new KNG-RAN*", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumedUeUsesTheNewKeys.watch : Watch resumedUeUsesTheNewKeys where read := onProtectedOccasion "receives an RRCResume" resumedUeUsesTheNewKeysCases

def resumeNeedsTheVerificationCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the verification of the RRCResume is successful"], deeds := ["deletes the old KRRCint", "saves the new KRRCint and KRRCenc, and the new KUPenc and KUPint if derived, in its current AS security context", "sends the RRCResumeComplete on SRB1 ciphered and integrity protected with the new KRRCint and KRRCenc"] }]

/-- If it is wrong, the UE keeps the old KRRCint, does not take the new keys into its context and sends no RRCResumeComplete. -/
abbrev resumeNeedsTheVerification : Rule (SecurityStep "receives an RRCResume") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resumeNeedsTheVerificationCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the verification of the RRCResume is successful", false)], deed := "deletes the old KRRCint", done := false }
  broken := { roles := ["UE"], facts := [("the verification of the RRCResume is successful", false)], deed := "deletes the old KRRCint", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeNeedsTheVerification.watch : Watch resumeNeedsTheVerification where read := onProtectedOccasion "receives an RRCResume" resumeNeedsTheVerificationCases

def rejectedUeGoesBackCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["deletes the newly derived KNG-RAN*, RRC keys and UP keys", "keeps the current KRRCint and the KgNB or NH in its AS context"] }]

/-- The UE deletes the keys that it derived for this attempt: KNG-RAN* and those of RRC and user data. It keeps the KRRCint and the KgNB or NH of its context. -/
abbrev rejectedUeGoesBack : Rule (SecurityStep "receives an RRCReject in answer to its RRCResumeRequest") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rejectedUeGoesBackCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "deletes the newly derived KNG-RAN*, RRC keys and UP keys", done := true }
  broken := { roles := ["UE"], deed := "deletes the newly derived KNG-RAN*, RRC keys and UP keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectedUeGoesBack.watch : Watch rejectedUeGoesBack where read := onProtectedOccasion "receives an RRCReject in answer to its RRCResumeRequest" rejectedUeGoesBackCases

def resumedUeMayExchangeDataCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it has received and processed the RRCResume"], deeds := ["receives data on the DRB"] },
   { who := ["UE"], so := ["the RRCResumeComplete has been sent successfully"], deeds := ["sends uplink data on the DRB"] }]

/-- The UE can receive user data once it has processed the RRCResume, and send some once the RRCResumeComplete has gone. -/
abbrev resumedUeMayExchangeData : Rule (SecurityStep "has user data on a DRB while its connection is being resumed") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase resumedUeMayExchangeDataCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it has received and processed the RRCResume", true)], deed := "receives data on the DRB", done := true }
  broken := { roles := ["UE"], facts := [("it has received and processed the RRCResume", true)], deed := "receives data on the DRB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumedUeMayExchangeData.watch : Watch resumedUeMayExchangeData where read := onProtectedOccasion "has user data on a DRB while its connection is being resumed" resumedUeMayExchangeDataCases

def dataWaitsForTheResumeCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it has received and processed the RRCResume"], deeds := ["receives data on the DRB"] },
   { who := ["UE"], no := ["the RRCResumeComplete has been sent successfully"], deeds := ["sends uplink data on the DRB"] }]

/-- Before these moments it does neither. -/
abbrev dataWaitsForTheResume : Rule (SecurityStep "has user data on a DRB while its connection is being resumed") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dataWaitsForTheResumeCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it has received and processed the RRCResume", false)], deed := "receives data on the DRB", done := false }
  broken := { roles := ["UE"], facts := [("it has received and processed the RRCResume", false)], deed := "receives data on the DRB", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataWaitsForTheResume.watch : Watch dataWaitsForTheResume where read := onProtectedOccasion "has user data on a DRB while its connection is being resumed" dataWaitsForTheResumeCases

def pathSwitchFollowsTheResumeCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["performs a Path Switch procedure with the AMF"] },
   { who := ["AMF"], deeds := ["verifies the UE security capabilities as in 6.7.3.1"] },
   { who := ["SMF"], deeds := ["verifies the UP security policy as in 6.6.1"] }]

/-- The new node runs a path switch with the AMF. The AMF checks the security capabilities of the UE as in 6.7.3.1, and the SMF the UP security policy as in 6.6.1. -/
abbrev pathSwitchFollowsTheResume : Rule (SecurityStep "has a UE that went from RRC_INACTIVE to RRC_CONNECTED with success") where
  sources := [⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB", "AMF", "SMF"]
  applies x := x.inCase pathSwitchFollowsTheResumeCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "performs a Path Switch procedure with the AMF", done := true }
  broken := { roles := ["NG-RAN"], deed := "performs a Path Switch procedure with the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSwitchFollowsTheResume.watch : Watch pathSwitchFollowsTheResume where read := onProtectedOccasion "has a UE that went from RRC_INACTIVE to RRC_CONNECTED with success" pathSwitchFollowsTheResumeCases

/-! ## update of the notification area (33.501 6.8.2.2) -/

def freshPairComesBeforeTheReleaseCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it chooses the algorithms of the source", "it sends the UE directly back to RRC_INACTIVE"], deeds := ["performs a Path Switch procedure before it sends the RRCRelease", "sets the NCC of the RRCRelease to that of the fresh pair received from the AMF"] }]

/-- A new node that chooses the algorithms of the source and sends the UE straight back to RRC_INACTIVE first runs a path switch with the AMF. The NCC of its RRCRelease is that of the fresh pair of NCC and NH received in the acknowledgement. -/
abbrev freshPairComesBeforeTheRelease : Rule (SecurityStep "has the context of a UE that resumes or updates its notification area, as the new node") where
  sources := [⟨"33.501", "6.8.2.2.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase freshPairComesBeforeTheReleaseCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it chooses the algorithms of the source", true), ("it sends the UE directly back to RRC_INACTIVE", true)], deed := "performs a Path Switch procedure before it sends the RRCRelease", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it chooses the algorithms of the source", true), ("it sends the UE directly back to RRC_INACTIVE", true)], deed := "performs a Path Switch procedure before it sends the RRCRelease", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def freshPairComesBeforeTheRelease.watch : Watch freshPairComesBeforeTheRelease where read := onProtectedOccasion "has the context of a UE that resumes or updates its notification area, as the new node" freshPairComesBeforeTheReleaseCases

def sourceMayKeepTheContextCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["decides not to relocate the UE context to the new node"] }]

/-- The source may decide to keep the context of the UE. -/
abbrev sourceMayKeepTheContext : Rule (SecurityStep "has validated the token in a RETRIEVE UE CONTEXT REQUEST for a notification area update") where
  sources := [⟨"33.501", "6.8.2.2.2"⟩]
  strength := .may
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase sourceMayKeepTheContextCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "decides not to relocate the UE context to the new node", done := true }
  broken := { roles := ["NG-RAN"], deed := "decides not to relocate the UE context to the new node", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceMayKeepTheContext.watch : Watch sourceMayKeepTheContext where read := onProtectedOccasion "has validated the token in a RETRIEVE UE CONTEXT REQUEST for a notification area update" sourceMayKeepTheContextCases

def sourceReleasesThroughTheNewNodeCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it keeps the UE context"], deeds := ["builds the RRCRelease with a fresh I-RNTI", "encrypts and integrity protects the RRCRelease with the RRC keys derived from the new KNG-RAN*", "sends the protected RRCRelease to the new node in a RETRIEVE UE CONTEXT FAILURE"] }]

/-- It then makes an RRCRelease with a fresh I-RNTI, ciphers it and protects its integrity with the RRC keys that come from the new KNG-RAN*, as for an RRCResume, and sends it to the new node in a RETRIEVE UE CONTEXT FAILURE. -/
abbrev sourceReleasesThroughTheNewNode : Rule (SecurityStep "has validated the token in a RETRIEVE UE CONTEXT REQUEST for a notification area update") where
  sources := [⟨"33.501", "6.8.2.2.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase sourceReleasesThroughTheNewNodeCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it keeps the UE context", true)], deed := "builds the RRCRelease with a fresh I-RNTI", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it keeps the UE context", true)], deed := "builds the RRCRelease with a fresh I-RNTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceReleasesThroughTheNewNode.watch : Watch sourceReleasesThroughTheNewNode where read := onProtectedOccasion "has validated the token in a RETRIEVE UE CONTEXT REQUEST for a notification area update" sourceReleasesThroughTheNewNodeCases

end FiveG.Security
