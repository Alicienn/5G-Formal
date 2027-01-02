import FiveG.Security.Events

/-! The keys and the token with which a UE re-establishes its RRC connection at a gNB (33.501 6.11), and the check of the PDCP COUNTs (6.13).
The source gNB is the one where the UE last had an active RRC connection, the target gNB the one to which it sends its request.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## re-establishment of the RRC connection: preparation (33.501 6.11) -/

def sourceMayPrepareSeveralCellsCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["prepares KNG-RAN* keys and tokens for several cells of the target gNB", "prepares KNG-RAN* keys and tokens for several cells of its own"] }]

/-- So that a UE can re-establish its connection in another cell than the target one, the source gNB may prepare a key and a token for several cells of the target gNB, and for several of its own. -/
abbrev sourceMayPrepareSeveralCells : Rule (SecurityStep "prepares a handover as the source gNB") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .may
  actors := ["gNB"]
  applies x := x.inCase sourceMayPrepareSeveralCellsCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "prepares KNG-RAN* keys and tokens for several cells of the target gNB", done := true }
  broken := { roles := ["gNB"], deed := "prepares KNG-RAN* keys and tokens for several cells of the target gNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceMayPrepareSeveralCells.watch : Watch sourceMayPrepareSeveralCells where read := onOccasion "prepares a handover as the source gNB" sourceMayPrepareSeveralCellsCases

def preparedKeyIsOfTheCellCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["derives each KNG-RAN* as in A.11 or A.12 from the PCI and the ARFCN-DL of its cell"] }]

/-- Each KNG-RAN* comes from the PCI and the downlink frequency of its own cell. -/
abbrev preparedKeyIsOfTheCell : Rule (SecurityStep "prepares a handover as the source gNB") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase preparedKeyIsOfTheCellCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "derives each KNG-RAN* as in A.11 or A.12 from the PCI and the ARFCN-DL of its cell", done := true }
  broken := { roles := ["gNB"], deed := "derives each KNG-RAN* as in A.11 or A.12 from the PCI and the ARFCN-DL of its cell", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparedKeyIsOfTheCell.watch : Watch preparedKeyIsOfTheCell where read := onOccasion "prepares a handover as the source gNB" preparedKeyIsOfTheCellCases

def preparationGivesKeysAndTokensCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it prepares cells of the target gNB for a re-establishment"], deeds := ["sends the target gNB the KNG-RAN* and the token of each prepared cell", "sends the target gNB the NCC of these keys", "sends the target gNB the UE 5G security capabilities", "sends the target gNB the security algorithms used in the source cell for the token"] }]

/-- For the cells that it prepares at the target gNB, the source gNB sends the key and the token of each, the NCC, the 5G security capabilities of the UE, and the algorithms with which the token was computed in the source cell. -/
abbrev preparationGivesKeysAndTokens : Rule (SecurityStep "prepares a handover as the source gNB") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase preparationGivesKeysAndTokensCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it prepares cells of the target gNB for a re-establishment", true)], deed := "sends the target gNB the KNG-RAN* and the token of each prepared cell", done := true }
  broken := { roles := ["gNB"], facts := [("it prepares cells of the target gNB for a re-establishment", true)], deed := "sends the target gNB the KNG-RAN* and the token of each prepared cell", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparationGivesKeysAndTokens.watch : Watch preparationGivesKeysAndTokens where read := onOccasion "prepares a handover as the source gNB" preparationGivesKeysAndTokensCases

def tokenHasItsInputsCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["uses the NIA negotiated in the 5G AS security context of the source gNB", "sets KEY to KRRCint of the source cell", "sets all the bits of BEARER to 1", "sets DIRECTION to 1", "sets all the bits of COUNT to 1", "takes source C-RNTI, source PCI and target Cell-ID as inputs", "takes the 16 least significant bits of the output as the token"] }]

/-- The token is the end of the output of the integrity algorithm negotiated with the source gNB. Its message names the source cell, the UE there and the cell where the request goes. -/
abbrev tokenHasItsInputs : Rule (SecurityStep "calculates a token for an RRC re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase tokenHasItsInputsCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "uses the NIA negotiated in the 5G AS security context of the source gNB", done := true }
  broken := { roles := ["gNB"], deed := "uses the NIA negotiated in the 5G AS security context of the source gNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenHasItsInputs.watch : Watch tokenHasItsInputs where read := onOccasion "calculates a token for an RRC re-establishment" tokenHasItsInputsCases

def sourceKeyIsKeptByTheUeCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the handover or the re-establishment has been completed with success", "it has deleted KgNB for another reason"], deeds := ["keeps the KgNB used in the source cell"] }]

/-- Until the handover or the re-establishment has succeeded, the UE keeps the KgNB of the source cell, unless it deletes it for another reason, such as leaving the connected state. -/
abbrev sourceKeyIsKeptByTheUe : Rule (SecurityStep "is in a handover or a connection re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sourceKeyIsKeptByTheUeCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the handover or the re-establishment has been completed with success", false), ("it has deleted KgNB for another reason", false)], deed := "keeps the KgNB used in the source cell", done := true }
  broken := { roles := ["UE"], facts := [("the handover or the re-establishment has been completed with success", false), ("it has deleted KgNB for another reason", false)], deed := "keeps the KgNB used in the source cell", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceKeyIsKeptByTheUe.watch : Watch sourceKeyIsKeptByTheUe where read := onOccasion "is in a handover or a connection re-establishment" sourceKeyIsKeptByTheUeCases

def preparedKeysServeXnOnlyCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it is an Xn handover"], deeds := ["uses the received KNG-RAN* keys"] },
   { who := ["gNB"], so := ["it is an N2 handover"], deeds := ["discards the KNG-RAN* keys received from the source gNB", "derives the KNG-RAN* keys as in A.11 or A.12 from the fresh {NH, NCC} pair of the AMF"] }]

/-- After an Xn handover the target gNB uses the prepared keys. After an N2 handover it drops them, and derives its own from the fresh pair of the AMF. -/
abbrev preparedKeysServeXnOnly : Rule (SecurityStep "has received KNG-RAN* keys for several cells from the source gNB") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase preparedKeysServeXnOnlyCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it is an Xn handover", true)], deed := "uses the received KNG-RAN* keys", done := true }
  broken := { roles := ["gNB"], facts := [("it is an Xn handover", true)], deed := "uses the received KNG-RAN* keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparedKeysServeXnOnly.watch : Watch preparedKeysServeXnOnly where read := onOccasion "has received KNG-RAN* keys for several cells from the source gNB" preparedKeysServeXnOnlyCases

/-! ## re-establishment of the RRC connection: request and answer (33.501 6.11) -/

def requestHasTheTokenCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["includes the token of the cell that it tries to reconnect to", "sends the request on SRB0"] }]

/-- The request holds the token of the cell to which the UE tries to reconnect, and goes over SRB0. -/
abbrev requestHasTheToken : Rule (SecurityStep "sends an RRCReestablishmentRequest") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestHasTheTokenCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "includes the token of the cell that it tries to reconnect to", done := true }
  broken := { roles := ["UE"], deed := "includes the token of the cell that it tries to reconnect to", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHasTheToken.watch : Watch requestHasTheToken where read := onOccasion "sends an RRCReestablishmentRequest" requestHasTheTokenCases

def requestHasNoIntegrityCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["protects the integrity of the request"] }]

/-- On SRB0 the request has no integrity protection. -/
abbrev requestHasNoIntegrity : Rule (SecurityStep "sends an RRCReestablishmentRequest") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestHasNoIntegrityCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "protects the integrity of the request", done := false }
  broken := { roles := ["UE"], deed := "protects the integrity of the request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHasNoIntegrity.watch : Watch requestHasNoIntegrity where read := onOccasion "sends an RRCReestablishmentRequest" requestHasNoIntegrityCases

def preparedGnbChecksTheTokenCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it has prepared a KNG-RAN* and a token for this cell"], deeds := ["validates the received token"] }]

/-- A target gNB with a key and a token for this cell checks the token itself. -/
abbrev preparedGnbChecksTheToken : Rule (SecurityStep "receives an RRCReestablishmentRequest as the target gNB") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase preparedGnbChecksTheTokenCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it has prepared a KNG-RAN* and a token for this cell", true)], deed := "validates the received token", done := true }
  broken := { roles := ["gNB"], facts := [("it has prepared a KNG-RAN* and a token for this cell", true)], deed := "validates the received token", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparedGnbChecksTheToken.watch : Watch preparedGnbChecksTheToken where read := onOccasion "receives an RRCReestablishmentRequest as the target gNB" preparedGnbChecksTheTokenCases

def unpreparedGnbAsksTheSourceCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["it has prepared a KNG-RAN* and a token for this cell"], deeds := ["extracts C-RNTI and PCI from the request", "sends the source gNB found by the PCI an Xn-AP Retrieve UE Context Request", "gives C-RNTI, PCI, the token and the target Cell-ID in it"] }]

/-- Without them, it reads C-RNTI and PCI in the request, and asks the source gNB, found by the PCI, for the context of the UE, with what the source gNB needs to check the request. -/
abbrev unpreparedGnbAsksTheSource : Rule (SecurityStep "receives an RRCReestablishmentRequest as the target gNB") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase unpreparedGnbAsksTheSourceCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it has prepared a KNG-RAN* and a token for this cell", false)], deed := "extracts C-RNTI and PCI from the request", done := true }
  broken := { roles := ["gNB"], facts := [("it has prepared a KNG-RAN* and a token for this cell", false)], deed := "extracts C-RNTI and PCI from the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unpreparedGnbAsksTheSource.watch : Watch unpreparedGnbAsksTheSource where read := onOccasion "receives an RRCReestablishmentRequest as the target gNB" unpreparedGnbAsksTheSourceCases

def sourceVerifiesTheReestablishmentCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["retrieves the stored UE context by the C-RNTI", "verifies the token"] }]

/-- The source gNB finds the stored context by the C-RNTI, and verifies the token. -/
abbrev sourceVerifiesTheReestablishment : Rule (SecurityStep "receives a Retrieve UE Context Request for a re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase sourceVerifiesTheReestablishmentCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "retrieves the stored UE context by the C-RNTI", done := true }
  broken := { roles := ["gNB"], deed := "retrieves the stored UE context by the C-RNTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceVerifiesTheReestablishment.watch : Watch sourceVerifiesTheReestablishment where read := onOccasion "receives a Retrieve UE Context Request for a re-establishment" sourceVerifiesTheReestablishmentCases

def sourceGivesTheContextCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["the verification of the token is successful"], deeds := ["calculates KNG-RAN* from the target PCI, the target ARFCN-DL and its KgNB or NH", "answers with an Xn-AP Retrieve UE Context Response with the UE context and its 5G AS security context"] },
   { who := ["gNB"], so := ["the verification of the token is successful", "it has an unused pair of {NCC, NH}"], deeds := ["derives KNG-RAN* vertically as in A.11"] },
   { who := ["gNB"], so := ["the verification of the token is successful"], no := ["it has an unused pair of {NCC, NH}"], deeds := ["derives KNG-RAN* horizontally as in A.11"] }]

/-- After a successful check, it calculates KNG-RAN* for the target cell, vertically if it has an unused pair and horizontally if not, and answers with the context and its AS security context. -/
abbrev sourceGivesTheContext : Rule (SecurityStep "receives a Retrieve UE Context Request for a re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase sourceGivesTheContextCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("the verification of the token is successful", true)], deed := "calculates KNG-RAN* from the target PCI, the target ARFCN-DL and its KgNB or NH", done := true }
  broken := { roles := ["gNB"], facts := [("the verification of the token is successful", true)], deed := "calculates KNG-RAN* from the target PCI, the target ARFCN-DL and its KgNB or NH", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceGivesTheContext.watch : Watch sourceGivesTheContext where read := onOccasion "receives a Retrieve UE Context Request for a re-establishment" sourceGivesTheContextCases

def wrongTokenGetsNoContextCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["the verification of the token is successful"], deeds := ["answers with an Xn-AP Retrieve UE Context Response with the UE context and its 5G AS security context"] }]

/-- After a failed check, the source gNB does not give the context. -/
abbrev wrongTokenGetsNoContext : Rule (SecurityStep "receives a Retrieve UE Context Request for a re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase wrongTokenGetsNoContextCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("the verification of the token is successful", false)], deed := "answers with an Xn-AP Retrieve UE Context Response with the UE context and its 5G AS security context", done := false }
  broken := { roles := ["gNB"], facts := [("the verification of the token is successful", false)], deed := "answers with an Xn-AP Retrieve UE Context Response with the UE context and its 5G AS security context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongTokenGetsNoContext.watch : Watch wrongTokenGetsNoContext where read := onOccasion "receives a Retrieve UE Context Request for a re-establishment" wrongTokenGetsNoContextCases

def sourceMayLookUpTheTargetCellCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["obtains the target PCI and the target ARFCN-DL from a cell configuration database by the target Cell-ID"] }]

/-- It may find PCI and frequency of the target cell in its configuration by means of the target Cell-ID. -/
abbrev sourceMayLookUpTheTargetCell : Rule (SecurityStep "receives a Retrieve UE Context Request for a re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .may
  actors := ["gNB"]
  applies x := x.inCase sourceMayLookUpTheTargetCellCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "obtains the target PCI and the target ARFCN-DL from a cell configuration database by the target Cell-ID", done := true }
  broken := { roles := ["gNB"], deed := "obtains the target PCI and the target ARFCN-DL from a cell configuration database by the target Cell-ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceMayLookUpTheTargetCell.watch : Watch sourceMayLookUpTheTargetCell where read := onOccasion "receives a Retrieve UE Context Request for a re-establishment" sourceMayLookUpTheTargetCellCases

def algorithmsOfTheSourceAreCheckedCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["the verification of the token is successful"], deeds := ["checks whether it supports the ciphering and integrity algorithms used in the source cell"] }]

/-- With a valid token, the target gNB checks whether it supports the algorithms that the UE used in its last cell. -/
abbrev algorithmsOfTheSourceAreChecked : Rule (SecurityStep "has the result of the verification of the token of a re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase algorithmsOfTheSourceAreCheckedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("the verification of the token is successful", true)], deed := "checks whether it supports the ciphering and integrity algorithms used in the source cell", done := true }
  broken := { roles := ["gNB"], facts := [("the verification of the token is successful", true)], deed := "checks whether it supports the ciphering and integrity algorithms used in the source cell", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmsOfTheSourceAreChecked.watch : Watch algorithmsOfTheSourceAreChecked where read := onOccasion "has the result of the verification of the token of a re-establishment" algorithmsOfTheSourceAreCheckedCases

def targetReestablishesCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["the verification of the token is successful", "it supports the ciphering and integrity algorithms used in the source cell"], deeds := ["uses the KNG-RAN* of the selected cell as KgNB", "derives the new KRRCint and KRRCenc from KgNB and the AS algorithms of the source cell", "responds with an RRCReestablishment that contains the received NCC", "sends the RRCReestablishment on SRB1, integrity protected in PDCP with the new KRRCint"] }]

/-- If it supports them, even if it would choose others, it takes the KNG-RAN* of this cell as KgNB, and derives new RRC keys with the algorithms of the source cell. Its answer holds the NCC that it received, and goes on SRB1 with the new integrity key. -/
abbrev targetReestablishes : Rule (SecurityStep "has the result of the verification of the token of a re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase targetReestablishesCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("the verification of the token is successful", true), ("it supports the ciphering and integrity algorithms used in the source cell", true)], deed := "uses the KNG-RAN* of the selected cell as KgNB", done := true }
  broken := { roles := ["gNB"], facts := [("the verification of the token is successful", true), ("it supports the ciphering and integrity algorithms used in the source cell", true)], deed := "uses the KNG-RAN* of the selected cell as KgNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetReestablishes.watch : Watch targetReestablishes where read := onOccasion "has the result of the verification of the token of a re-establishment" targetReestablishesCases

def targetStartsAgainCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["the verification of the token is successful"], deeds := ["replies with an RRCSetup", "sends the RRCSetup on SRB0"] },
   { who := ["gNB"], so := ["the verification of the token is successful"], no := ["it supports the ciphering and integrity algorithms used in the source cell"], deeds := ["replies with an RRCSetup", "sends the RRCSetup on SRB0"] }]

/-- If the token is wrong or the algorithms are not supported, the answer is an RRCSetup on SRB0. -/
abbrev targetStartsAgain : Rule (SecurityStep "has the result of the verification of the token of a re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase targetStartsAgainCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("the verification of the token is successful", false)], deed := "replies with an RRCSetup", done := true }
  broken := { roles := ["gNB"], facts := [("the verification of the token is successful", false)], deed := "replies with an RRCSetup", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetStartsAgain.watch : Watch targetStartsAgain where read := onOccasion "has the result of the verification of the token of a re-establishment" targetStartsAgainCases

def targetDoesNotReestablishCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["the verification of the token is successful"], deeds := ["responds with an RRCReestablishment that contains the received NCC", "protects the integrity of the RRCSetup"] },
   { who := ["gNB"], so := ["the verification of the token is successful"], no := ["it supports the ciphering and integrity algorithms used in the source cell"], deeds := ["responds with an RRCReestablishment that contains the received NCC", "protects the integrity of the RRCSetup"] }]

/-- In these two cases there is no RRCReestablishment, and the RRCSetup has no integrity protection. -/
abbrev targetDoesNotReestablish : Rule (SecurityStep "has the result of the verification of the token of a re-establishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase targetDoesNotReestablishCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("the verification of the token is successful", false)], deed := "responds with an RRCReestablishment that contains the received NCC", done := false }
  broken := { roles := ["gNB"], facts := [("the verification of the token is successful", false)], deed := "responds with an RRCReestablishment that contains the received NCC", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetDoesNotReestablish.watch : Watch targetDoesNotReestablish where read := onOccasion "has the result of the verification of the token of a re-establishment" targetDoesNotReestablishCases

def ueSynchronizesItsNhCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the received NCC differs from its own current NCC"], deeds := ["synchronizes its NH as in A.10 before it derives KNG-RAN*"] }]

/-- If the received NCC is not its own, the UE first brings its NH up to it, as in A.10. -/
abbrev ueSynchronizesItsNh : Rule (SecurityStep "receives an RRCReestablishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSynchronizesItsNhCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the received NCC differs from its own current NCC", true)], deed := "synchronizes its NH as in A.10 before it derives KNG-RAN*", done := true }
  broken := { roles := ["UE"], facts := [("the received NCC differs from its own current NCC", true)], deed := "synchronizes its NH as in A.10 before it derives KNG-RAN*", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSynchronizesItsNh.watch : Watch ueSynchronizesItsNh where read := onOccasion "receives an RRCReestablishment" ueSynchronizesItsNhCases

def ueDerivesAndVerifiesCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives KNG-RAN* as in A.11 or A.12 from the PCI and the ARFCN-DL of the selected cell", "uses this KNG-RAN* as KgNB", "derives the new RRC keys from KgNB and the AS algorithms used with the source cell", "verifies the PDCP MAC-I of the message with the new KRRCint"] }]

/-- The UE derives KNG-RAN* for the selected cell, takes it as KgNB, derives the RRC keys with the algorithms of the source cell, and verifies the message with the new integrity key. -/
abbrev ueDerivesAndVerifies : Rule (SecurityStep "receives an RRCReestablishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDerivesAndVerifiesCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KNG-RAN* as in A.11 or A.12 from the PCI and the ARFCN-DL of the selected cell", done := true }
  broken := { roles := ["UE"], deed := "derives KNG-RAN* as in A.11 or A.12 from the PCI and the ARFCN-DL of the selected cell", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDerivesAndVerifies.watch : Watch ueDerivesAndVerifies where read := onOccasion "receives an RRCReestablishment" ueDerivesAndVerifiesCases

def ueCompletesTheReestablishmentCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the PDCP MAC-I of the message is correct"], deeds := ["responds with an RRCReestablishmentComplete on SRB1", "protects the integrity of the RRCReestablishmentComplete with the new RRC keys", "ciphers the RRCReestablishmentComplete with the new RRC keys"] }]

/-- If the message is genuine, the UE answers on SRB1, with both protections of the new RRC keys. -/
abbrev ueCompletesTheReestablishment : Rule (SecurityStep "receives an RRCReestablishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueCompletesTheReestablishmentCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the PDCP MAC-I of the message is correct", true)], deed := "responds with an RRCReestablishmentComplete on SRB1", done := true }
  broken := { roles := ["UE"], facts := [("the PDCP MAC-I of the message is correct", true)], deed := "responds with an RRCReestablishmentComplete on SRB1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueCompletesTheReestablishment.watch : Watch ueCompletesTheReestablishment where read := onOccasion "receives an RRCReestablishment" ueCompletesTheReestablishmentCases

def forgedReestablishmentIsNotCompletedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the PDCP MAC-I of the message is correct"], deeds := ["responds with an RRCReestablishmentComplete on SRB1"] }]

/-- If it is not, the UE does not complete the procedure. -/
abbrev forgedReestablishmentIsNotCompleted : Rule (SecurityStep "receives an RRCReestablishment") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forgedReestablishmentIsNotCompletedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the PDCP MAC-I of the message is correct", false)], deed := "responds with an RRCReestablishmentComplete on SRB1", done := false }
  broken := { roles := ["UE"], facts := [("the PDCP MAC-I of the message is correct", false)], deed := "responds with an RRCReestablishmentComplete on SRB1", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgedReestablishmentIsNotCompleted.watch : Watch forgedReestablishmentIsNotCompleted where read := onOccasion "receives an RRCReestablishment" forgedReestablishmentIsNotCompletedCases

def otherBearersComeBackProtectedCases : List SecurityCase :=
  [{ who := ["gNB", "UE"], deeds := ["protects the integrity of each message of the procedure", "ciphers each message of the procedure"] }]

/-- Each message of the reconfiguration that brings back the other radio bearers is integrity protected and ciphered. -/
abbrev otherBearersComeBackProtected : Rule (SecurityStep "re-establishes the remaining radio bearers by an RRC reconfiguration") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["gNB", "UE"]
  applies x := x.inCase otherBearersComeBackProtectedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "protects the integrity of each message of the procedure", done := true }
  broken := { roles := ["gNB"], deed := "protects the integrity of each message of the procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherBearersComeBackProtected.watch : Watch otherBearersComeBackProtected where read := onOccasion "re-establishes the remaining radio bearers by an RRC reconfiguration" otherBearersComeBackProtectedCases

def setupMeansANewConnectionCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["performs the RRC connection establishment as from RRC_IDLE"] }]

/-- The UE then establishes a connection as if it came from RRC_IDLE. -/
abbrev setupMeansANewConnection : Rule (SecurityStep "receives an RRCSetup in answer to its RRCReestablishmentRequest") where
  sources := [⟨"33.501", "6.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase setupMeansANewConnectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "performs the RRC connection establishment as from RRC_IDLE", done := true }
  broken := { roles := ["UE"], deed := "performs the RRC connection establishment as from RRC_IDLE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupMeansANewConnection.watch : Watch setupMeansANewConnection where read := onOccasion "receives an RRCSetup in answer to its RRCReestablishmentRequest" setupMeansANewConnectionCases

/-! ## check of the PDCP COUNTs (33.501 6.13 and 6.10.6) -/

def counterCheckIsOptionalCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["uses the PDCP COUNT check procedure"] }]

/-- The gNB may use this procedure to authenticate the UE locally from time to time. -/
abbrev counterCheckIsOptional : Rule (SecurityStep "serves the radio bearers of a UE") where
  sources := [⟨"33.501", "6.13"⟩]
  strength := .may
  actors := ["gNB"]
  applies x := x.inCase counterCheckIsOptionalCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "uses the PDCP COUNT check procedure", done := true }
  broken := { roles := ["gNB"], deed := "uses the PDCP COUNT check procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def counterCheckIsOptional.watch : Watch counterCheckIsOptional where read := onOccasion "serves the radio bearers of a UE" counterCheckIsOptionalCases

def countsAreMonitoredCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["monitors the PDCP COUNT values of each radio bearer"] },
   { who := ["gNB"], so := ["a PDCP COUNT has reached a critical checking value"], deeds := ["sends the UE a Counter Check"] }]

/-- A gNB that uses it watches the PDCP COUNTs of each radio bearer, and sends a Counter Check as soon as one reaches a checking value. -/
abbrev countsAreMonitored : Rule (SecurityStep "uses the PDCP COUNT check procedure") where
  sources := [⟨"33.501", "6.13"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase countsAreMonitoredCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "monitors the PDCP COUNT values of each radio bearer", done := true }
  broken := { roles := ["gNB"], deed := "monitors the PDCP COUNT values of each radio bearer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsAreMonitored.watch : Watch countsAreMonitored where read := onOccasion "uses the PDCP COUNT check procedure" countsAreMonitoredCases

def noCheckWithoutACriticalValueCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["a PDCP COUNT has reached a critical checking value", "an SN has requested the check"], deeds := ["sends the UE a Counter Check"] }]

/-- It is a checking value that starts the procedure: without one, and without the request of a secondary node, no Counter Check is sent. -/
abbrev noCheckWithoutACriticalValue : Rule (SecurityStep "uses the PDCP COUNT check procedure") where
  sources := [⟨"33.501", "6.13"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase noCheckWithoutACriticalValueCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("a PDCP COUNT has reached a critical checking value", false), ("an SN has requested the check", false)], deed := "sends the UE a Counter Check", done := false }
  broken := { roles := ["gNB"], facts := [("a PDCP COUNT has reached a critical checking value", false), ("an SN has requested the check", false)], deed := "sends the UE a Counter Check", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCheckWithoutACriticalValue.watch : Watch noCheckWithoutACriticalValue where read := onOccasion "uses the PDCP COUNT check procedure" noCheckWithoutACriticalValueCases

def counterCheckGivesTheCountsCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["gives the most significant parts of the PDCP COUNT values of each active radio bearer", "protects the integrity of the message"] }]

/-- The message holds the most significant parts of the PDCP COUNTs of each active radio bearer, and its integrity is protected. -/
abbrev counterCheckGivesTheCounts : Rule (SecurityStep "sends a Counter Check") where
  sources := [⟨"33.501", "6.13"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase counterCheckGivesTheCountsCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "gives the most significant parts of the PDCP COUNT values of each active radio bearer", done := true }
  broken := { roles := ["gNB"], deed := "gives the most significant parts of the PDCP COUNT values of each active radio bearer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def counterCheckGivesTheCounts.watch : Watch counterCheckGivesTheCounts where read := onOccasion "sends a Counter Check" counterCheckGivesTheCountsCases

def counterCheckIsAnsweredCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["compares the received PDCP COUNT values with those of its radio bearers", "responds with a Counter Check Response", "protects the integrity of the Counter Check Response"] }]

/-- The UE compares the values with its own, and answers in any case, with integrity protection. -/
abbrev counterCheckIsAnswered : Rule (SecurityStep "receives a Counter Check") where
  sources := [⟨"33.501", "6.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase counterCheckIsAnsweredCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "compares the received PDCP COUNT values with those of its radio bearers", done := true }
  broken := { roles := ["UE"], deed := "compares the received PDCP COUNT values with those of its radio bearers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def counterCheckIsAnswered.watch : Watch counterCheckIsAnswered where read := onOccasion "receives a Counter Check" counterCheckIsAnsweredCases

def differentCountsAreToldCases : List SecurityCase :=
  [{ who := ["UE"], so := ["one of its PDCP COUNT values differs from the received one"], deeds := ["gives its different PDCP COUNT values in the Counter Check Response"] }]

/-- The answer holds the values of the UE that differ. -/
abbrev differentCountsAreTold : Rule (SecurityStep "receives a Counter Check") where
  sources := [⟨"33.501", "6.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase differentCountsAreToldCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("one of its PDCP COUNT values differs from the received one", true)], deed := "gives its different PDCP COUNT values in the Counter Check Response", done := true }
  broken := { roles := ["UE"], facts := [("one of its PDCP COUNT values differs from the received one", true)], deed := "gives its different PDCP COUNT values in the Counter Check Response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def differentCountsAreTold.watch : Watch differentCountsAreTold where read := onOccasion "receives a Counter Check" differentCountsAreToldCases

def equalCountsAreNotToldCases : List SecurityCase :=
  [{ who := ["UE"], no := ["one of its PDCP COUNT values differs from the received one"], deeds := ["gives PDCP COUNT values in the Counter Check Response"] }]

/-- With nothing different, the answer holds no value. -/
abbrev equalCountsAreNotTold : Rule (SecurityStep "receives a Counter Check") where
  sources := [⟨"33.501", "6.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase equalCountsAreNotToldCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("one of its PDCP COUNT values differs from the received one", false)], deed := "gives PDCP COUNT values in the Counter Check Response", done := false }
  broken := { roles := ["UE"], facts := [("one of its PDCP COUNT values differs from the received one", false)], deed := "gives PDCP COUNT values in the Counter Check Response", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equalCountsAreNotTold.watch : Watch equalCountsAreNotTold where read := onOccasion "receives a Counter Check" equalCountsAreNotToldCases

def differenceMayHaveConsequencesCases : List SecurityCase :=
  [{ who := ["gNB", "MN"], so := ["it contains PDCP COUNT values"], deeds := ["releases the connection", "reports the difference of the PDCP COUNT values to the serving AMF or to an O&M server"] }]

/-- If the answer holds values, the node may release the connection, or report the difference to the AMF or to an O&M server, where the traffic can be analysed. -/
abbrev differenceMayHaveConsequences : Rule (SecurityStep "receives a Counter Check Response") where
  sources := [⟨"33.501", "6.10.6"⟩, ⟨"33.501", "6.13"⟩]
  strength := .may
  actors := ["gNB", "MN", "NG-RAN"]
  applies x := x.inCase differenceMayHaveConsequencesCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it contains PDCP COUNT values", true)], deed := "releases the connection", done := true }
  broken := { roles := ["gNB"], facts := [("it contains PDCP COUNT values", true)], deed := "releases the connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def differenceMayHaveConsequences.watch : Watch differenceMayHaveConsequences where read := onOccasion "receives a Counter Check Response" differenceMayHaveConsequencesCases

def equalCountsEndTheCheckCases : List SecurityCase :=
  [{ who := ["gNB"], no := ["it contains PDCP COUNT values"], deeds := ["ends the PDCP COUNT check procedure"] }]

/-- An answer without values ends the procedure. -/
abbrev equalCountsEndTheCheck : Rule (SecurityStep "receives a Counter Check Response") where
  sources := [⟨"33.501", "6.13"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase equalCountsEndTheCheckCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it contains PDCP COUNT values", false)], deed := "ends the PDCP COUNT check procedure", done := true }
  broken := { roles := ["gNB"], facts := [("it contains PDCP COUNT values", false)], deed := "ends the PDCP COUNT check procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equalCountsEndTheCheck.watch : Watch equalCountsEndTheCheck where read := onOccasion "receives a Counter Check Response" equalCountsEndTheCheckCases

def equalCountsHaveNoConsequenceCases : List SecurityCase :=
  [{ who := ["gNB", "MN"], no := ["it contains PDCP COUNT values"], deeds := ["releases the connection because of the check", "reports the difference of the PDCP COUNT values to the serving AMF or to an O&M server"] }]

/-- Without values in the answer, this check is no reason to release the connection or to report a difference. -/
abbrev equalCountsHaveNoConsequence : Rule (SecurityStep "receives a Counter Check Response") where
  sources := [⟨"33.501", "6.10.6"⟩, ⟨"33.501", "6.13"⟩]
  strength := .must
  actors := ["gNB", "MN", "NG-RAN"]
  applies x := x.inCase equalCountsHaveNoConsequenceCases
  demands x := x.done = false
  respected := { roles := ["gNB"], facts := [("it contains PDCP COUNT values", false)], deed := "releases the connection because of the check", done := false }
  broken := { roles := ["gNB"], facts := [("it contains PDCP COUNT values", false)], deed := "releases the connection because of the check", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equalCountsHaveNoConsequence.watch : Watch equalCountsHaveNoConsequence where read := onOccasion "receives a Counter Check Response" equalCountsHaveNoConsequenceCases

end FiveG.Security
