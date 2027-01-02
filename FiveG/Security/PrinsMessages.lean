import FiveG.Security.Events

/-! A message under PRINS (33.501 13.2.1, 13.2.4): how the sending SEPP reformats and encrypts it, what a Roaming Intermediary may add, and how the receiving SEPP verifies it.
The text follows a request from the cSEPP to the pSEPP and says that a response goes alike, so the rules speak of the sending and the receiving SEPP. The first intermediary is the one of the sending SEPP, the second the one of the receiving SEPP. "The clear part" is the clearTextEncapsulatedMessage, "the encrypted part" the dataToIntegrityProtectAndCipher, "the record" of an intermediary its modifiedDataToIntegrityProtect object.
The behaviour of intermediaries is not normative by a note of 13.2.4.8, while 13.2.4.5 obliges them: the rules take the body of the text. `BorderMessages.lean` has what the messages themselves show, and the key derivation. -/
namespace FiveG.Security

/-! ## From the function to N32-f (33.501 13.2.4.1, 13.2.4.8) -/

def messageIsPreparedForN32Cases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["parses the message", "reformats the message to produce the input of JWE", "applies JWE to the reformatted message", "puts the JWE object in the body of an HTTP/2 message", "sends this message towards the other SEPP over N32-f"] },
   { who := ["SEPP"], so := ["there is a Roaming Intermediary on the path"], deeds := ["sends this message to the first Roaming Intermediary"] }]

/-- The SEPP parses the message, reformats it as the input of JWE, applies JWE, puts the object in the body of a new HTTP/2 message, and sends it to the other SEPP, to the first intermediary where there is one. -/
abbrev messageIsPreparedForN32 : Rule (SecurityStep "sends over N32-f with PRINS a message received from an NF or an SCP") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.4.1"⟩, ⟨"33.501", "13.2.4.4.0"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase messageIsPreparedForN32Cases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "parses the message", done := true }
  broken := { roles := ["SEPP"], deed := "parses the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageIsPreparedForN32.watch : Watch messageIsPreparedForN32 where read := onOccasion "sends over N32-f with PRINS a message received from an NF or an SCP" messageIsPreparedForN32Cases

def encryptionIsEndToEndCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["encrypts the elements for the SEPP at the other end"] }]

/-- Elements are encrypted from one SEPP to the other. -/
abbrev encryptionIsEndToEnd : Rule (SecurityStep "sends over N32-f with PRINS a message received from an NF or an SCP") where
  sources := [⟨"33.501", "13.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase encryptionIsEndToEndCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "encrypts the elements for the SEPP at the other end", done := true }
  broken := { roles := ["SEPP"], deed := "encrypts the elements for the SEPP at the other end", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encryptionIsEndToEnd.watch : Watch encryptionIsEndToEnd where read := onOccasion "sends over N32-f with PRINS a message received from an NF or an SCP" encryptionIsEndToEndCases

def encryptedElementsAreNowhereInClearCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["includes in the clear an element that is encrypted elsewhere in the JSON object"] }]

/-- What is encrypted at one place of the object does not stand in clear at another. -/
abbrev encryptedElementsAreNowhereInClear : Rule (SecurityStep "sends over N32-f with PRINS a message received from an NF or an SCP") where
  sources := [⟨"33.501", "13.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase encryptedElementsAreNowhereInClearCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], deed := "includes in the clear an element that is encrypted elsewhere in the JSON object", done := false }
  broken := { roles := ["SEPP"], deed := "includes in the clear an element that is encrypted elsewhere in the JSON object", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encryptedElementsAreNowhereInClear.watch : Watch encryptedElementsAreNowhereInClear where read := onOccasion "sends over N32-f with PRINS a message received from an NF or an SCP" encryptedElementsAreNowhereInClearCases

/-! ## Reformatting (33.501 13.2.4.2, 13.2.4.3) -/

def messageBecomesTwoObjectsCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["makes dataToIntegrityProtect of the clear part and the metadata", "makes dataToIntegrityProtectAndCipher of the values that require encryption", "has in the clear part the complete original message except the values that require encryption"] }]

/-- Two objects are the input of JWE: dataToIntegrityProtect, with the clear part and the metadata, and dataToIntegrityProtectAndCipher, with the values that need encryption too. The clear part has the rest of the whole message: pseudo-headers, headers and body. -/
abbrev messageBecomesTwoObjects : Rule (SecurityStep "reformats a message for PRINS") where
  sources := [⟨"33.501", "13.2.4.2"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase messageBecomesTwoObjectsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "makes dataToIntegrityProtect of the clear part and the metadata", done := true }
  broken := { roles := ["SEPP"], deed := "makes dataToIntegrityProtect of the clear part and the metadata", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageBecomesTwoObjects.watch : Watch messageBecomesTwoObjects where read := onOccasion "reformats a message for PRINS" messageBecomesTwoObjectsCases

def clearPartHasNoSecretCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["an attribute value of the message requires encryption"], deeds := ["leaves in the clear part a value that requires encryption"] }]

/-- No value that needs encryption stays in the clear part. -/
abbrev clearPartHasNoSecret : Rule (SecurityStep "reformats a message for PRINS") where
  sources := [⟨"33.501", "13.2.4.2"⟩, ⟨"33.501", "13.2.4.3.1.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase clearPartHasNoSecretCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("an attribute value of the message requires encryption", true)], deed := "leaves in the clear part a value that requires encryption", done := false }
  broken := { roles := ["SEPP"], facts := [("an attribute value of the message requires encryption", true)], deed := "leaves in the clear part a value that requires encryption", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clearPartHasNoSecret.watch : Watch clearPartHasNoSecret where read := onOccasion "reformats a message for PRINS" clearPartHasNoSecretCases

def clearPartHasItsObjectsCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has Pseudo_Headers in the clear part", "has HTTP_Headers in the clear part as an array with one entry of name and value for each header", "has Payload in the clear part with a single entry for each attribute"] },
   { who := ["SEPP"], so := ["the message is an HTTP request"], deeds := ["has one entry each for :method, :path, :scheme and :authority"] },
   { who := ["SEPP"], no := ["the message is an HTTP request"], deeds := ["has :status in Pseudo_Headers"] }]

/-- The clear part has an object for the pseudo-headers, one for the headers and one for the payload. A request has an entry for each of its four pseudo-headers, a response its status. Each header is an entry of an array, with name and value; each attribute of the payload is an entry. -/
abbrev clearPartHasItsObjects : Rule (SecurityStep "reformats a message for PRINS") where
  sources := [⟨"33.501", "13.2.4.3.1.1"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase clearPartHasItsObjectsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "has Pseudo_Headers in the clear part", done := true }
  broken := { roles := ["SEPP"], deed := "has Pseudo_Headers in the clear part", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clearPartHasItsObjects.watch : Watch clearPartHasItsObjects where read := onOccasion "reformats a message for PRINS" clearPartHasItsObjectsCases

def pathIsSplitCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message is an HTTP request", "the path has several parts or a query parameter"], deeds := ["writes :path as an array with one element for each part"] }]

/-- A path of several parts, or with a query, is an array with an element for each part. -/
abbrev pathIsSplit : Rule (SecurityStep "reformats a message for PRINS") where
  sources := [⟨"33.501", "13.2.4.3.1.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase pathIsSplitCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message is an HTTP request", true), ("the path has several parts or a query parameter", true)], deed := "writes :path as an array with one element for each part", done := true }
  broken := { roles := ["SEPP"], facts := [("the message is an HTTP request", true), ("the path has several parts or a query parameter", true)], deed := "writes :path as an array with one element for each part", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathIsSplit.watch : Watch pathIsSplit where read := onOccasion "reformats a message for PRINS" pathIsSplitCases

def secretValuesMoveCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["an attribute value of the message requires encryption"], deeds := ["moves the value into an entry of its own in the encrypted part", "replaces the value in the clear part by encBlockIdx with the index of its entry"] }]

/-- Each value that needs encryption, from a pseudo-header, a header or the payload, is an entry of its own in the encrypted part. In the clear part, an encBlockIdx with the index of this entry takes its place. -/
abbrev secretValuesMove : Rule (SecurityStep "reformats a message for PRINS") where
  sources := [⟨"33.501", "13.2.4.3.1.1"⟩, ⟨"33.501", "13.2.4.3.2"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase secretValuesMoveCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("an attribute value of the message requires encryption", true)], deed := "moves the value into an entry of its own in the encrypted part", done := true }
  broken := { roles := ["SEPP"], facts := [("an attribute value of the message requires encryption", true)], deed := "moves the value into an entry of its own in the encrypted part", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secretValuesMove.watch : Watch secretValuesMove where read := onOccasion "reformats a message for PRINS" secretValuesMoveCases

def metadataAreGivenCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has the N32-f message ID in the metadata", "has the authorizedIPX ID in the metadata", "has the N32-f context ID in an element of its own in the metadata"] }]

/-- The metadata have the N32-f message ID, the authorizedIPX ID in every case, and the N32-f context ID in an element of its own. -/
abbrev metadataAreGiven : Rule (SecurityStep "reformats a message for PRINS") where
  sources := [⟨"33.501", "13.2.4.2"⟩, ⟨"33.501", "13.2.4.3.1.2"⟩, ⟨"33.501", "13.2.2.4.1"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase metadataAreGivenCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "has the N32-f message ID in the metadata", done := true }
  broken := { roles := ["SEPP"], deed := "has the N32-f message ID in the metadata", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metadataAreGiven.watch : Watch metadataAreGiven where read := onOccasion "reformats a message for PRINS" metadataAreGivenCases

def authorizedIntermediaryIsNamedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["a Roaming Intermediary is authorized to update the message"], deeds := ["sets the authorizedIPX ID to the first intermediary, chosen in the list exchanged over N32-c"] },
   { who := ["SEPP"], no := ["a Roaming Intermediary is authorized to update the message"], deeds := ["sets the authorizedIPX ID to null"] }]

/-- The authorizedIPX ID names the first intermediary on the way, one of those in the list exchanged over N32-c. It is null when none is authorized to change the message. -/
abbrev authorizedIntermediaryIsNamed : Rule (SecurityStep "reformats a message for PRINS") where
  sources := [⟨"33.501", "13.2.4.3.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase authorizedIntermediaryIsNamedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("a Roaming Intermediary is authorized to update the message", true)], deed := "sets the authorizedIPX ID to the first intermediary, chosen in the list exchanged over N32-c", done := true }
  broken := { roles := ["SEPP"], facts := [("a Roaming Intermediary is authorized to update the message", true)], deed := "sets the authorizedIPX ID to the first intermediary, chosen in the list exchanged over N32-c", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizedIntermediaryIsNamed.watch : Watch authorizedIntermediaryIsNamed where read := onOccasion "reformats a message for PRINS" authorizedIntermediaryIsNamedCases

def messageIdIsOfTheTransactionCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message is an HTTP request"], deeds := ["generates a unique 64-bit N32-f message ID for the transaction"] },
   { who := ["SEPP"], no := ["the message is an HTTP request"], deeds := ["uses the N32-f message ID of the request"] }]

/-- The message ID is a unique integer of 64 bits for one request and its response. The sender of the request makes it, and the response has the same. -/
abbrev messageIdIsOfTheTransaction : Rule (SecurityStep "reformats a message for PRINS") where
  sources := [⟨"33.501", "13.2.4.3.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase messageIdIsOfTheTransactionCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message is an HTTP request", true)], deed := "generates a unique 64-bit N32-f message ID for the transaction", done := true }
  broken := { roles := ["SEPP"], facts := [("the message is an HTTP request", true)], deed := "generates a unique 64-bit N32-f message ID for the transaction", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageIdIsOfTheTransaction.watch : Watch messageIdIsOfTheTransaction where read := onOccasion "reformats a message for PRINS" messageIdIsOfTheTransactionCases

/-! ## JWE, keys and nonces (33.501 13.2.4.4, 13.2.4.9) -/

def jweHasItsInputsCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["uses JWE of RFC 7516", "gives dataToIntegrityProtectAndCipher as plaintext", "gives dataToIntegrityProtect as additional authenticated data"] }]

/-- Messages are protected by JWE, with the encrypted part as plaintext and dataToIntegrityProtect as the additional authenticated data. -/
abbrev jweHasItsInputs : Rule (SecurityStep "protects a reformatted message with JWE") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.4.4.0"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase jweHasItsInputsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "uses JWE of RFC 7516", done := true }
  broken := { roles := ["SEPP"], deed := "uses JWE of RFC 7516", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jweHasItsInputs.watch : Watch jweHasItsInputs where read := onOccasion "protects a reformatted message with JWE" jweHasItsInputsCases

def jweHasItsFormCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["writes it in the Flattened JWE JSON Serialization", "uses the shared session key as the content encryption key", "sets the alg parameter to dir"] }]

/-- The object is in the flattened JSON serialization. The session key that the SEPPs share is the content encryption key of the algorithm in enc, and alg is dir. -/
abbrev jweHasItsForm : Rule (SecurityStep "protects a reformatted message with JWE") where
  sources := [⟨"33.501", "13.2.4.4.0"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase jweHasItsFormCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "writes it in the Flattened JWE JSON Serialization", done := true }
  broken := { roles := ["SEPP"], deed := "writes it in the Flattened JWE JSON Serialization", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jweHasItsForm.watch : Watch jweHasItsForm where read := onOccasion "protects a reformatted message with JWE" jweHasItsFormCases

def jweFollowsItsProfileCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["follows the JWE profile of 33.210"] }]

/-- The SEPP keeps to the JWE profile of 33.210 and its restrictions, also for the cipher suites in enc. -/
abbrev jweFollowsItsProfile : Rule (SecurityStep "protects a reformatted message with JWE") where
  sources := [⟨"33.501", "13.2.4.4.0"⟩, ⟨"33.501", "13.2.4.9"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase jweFollowsItsProfileCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "follows the JWE profile of 33.210", done := true }
  broken := { roles := ["SEPP"], deed := "follows the JWE profile of 33.210", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jweFollowsItsProfile.watch : Watch jweFollowsItsProfile where read := onOccasion "protects a reformatted message with JWE" jweFollowsItsProfileCases

def masterKeyIsExportedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["exports the keying material from the TLS session of the first N32-c connection", "derives the session keys and the IVs from the exported key as the master key"] },
   { who := ["SEPP"], so := ["the TLS session is of TLS 1.2"], deeds := ["uses the exporter of RFC 5705"] },
   { who := ["SEPP"], so := ["the TLS session is of TLS 1.3"], deeds := ["uses the exporter of RFC 8446 7.5"] }]

/-- Each SEPP exports keying material from the TLS session of the first N32-c connection, by the exporter of RFC 5705 with TLS 1.2 and by that of RFC 8446 with TLS 1.3. The key exported is the master key of the session keys and the IVs. -/
abbrev masterKeyIsExported : Rule (SecurityStep "derives the keys of an N32-f context") where
  sources := [⟨"33.501", "13.2.2.1"⟩, ⟨"33.501", "13.2.2.2"⟩, ⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase masterKeyIsExportedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "exports the keying material from the TLS session of the first N32-c connection", done := true }
  broken := { roles := ["SEPP"], deed := "exports the keying material from the TLS session of the first N32-c connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def masterKeyIsExported.watch : Watch masterKeyIsExported where read := onOccasion "derives the keys of an N32-f context" masterKeyIsExportedCases

def exporterHasItsArgumentsCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["gives the exporter the label EXPORTER_3GPP_N32_MASTER", "gives the exporter the empty string as context", "asks the exporter for 64 octets"] }]

/-- The exporter gets the label registered for N32, an empty context and the length 64. -/
abbrev exporterHasItsArguments : Rule (SecurityStep "derives the keys of an N32-f context") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase exporterHasItsArgumentsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "gives the exporter the label EXPORTER_3GPP_N32_MASTER", done := true }
  broken := { roles := ["SEPP"], deed := "gives the exporter the label EXPORTER_3GPP_N32_MASTER", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exporterHasItsArguments.watch : Watch exporterHasItsArguments where read := onOccasion "derives the keys of an N32-f context" exporterHasItsArgumentsCases

def twoPairsOfKeysAreDerivedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["derives two pairs of session keys", "derives two pairs of IV salts", "derives one session key or one IV salt in each run of N32-KDF"] }]

/-- Two pairs of session keys and two pairs of IV salts come from the master key, each by one run of the function. -/
abbrev twoPairsOfKeysAreDerived : Rule (SecurityStep "derives the keys of an N32-f context") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase twoPairsOfKeysAreDerivedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "derives two pairs of session keys", done := true }
  broken := { roles := ["SEPP"], deed := "derives two pairs of session keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoPairsOfKeysAreDerived.watch : Watch twoPairsOfKeysAreDerived where read := onOccasion "derives the keys of an N32-f context" twoPairsOfKeysAreDerivedCases

def onlyTheExpansionIsUsedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["uses HKDF-Extract"] }]

/-- The function uses the expansion of HKDF, without the extraction. -/
abbrev onlyTheExpansionIsUsed : Rule (SecurityStep "derives the keys of an N32-f context") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase onlyTheExpansionIsUsedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], deed := "uses HKDF-Extract", done := false }
  broken := { roles := ["SEPP"], deed := "uses HKDF-Extract", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheExpansionIsUsed.watch : Watch onlyTheExpansionIsUsed where read := onOccasion "derives the keys of an N32-f context" onlyTheExpansionIsUsedCases

def labelsFollowTheClientCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the SEPP that initiated N32-c is the HTTP client of the session"], deeds := ["uses the keys and the IV salts whose labels start with parallel"] },
   { who := ["SEPP"], no := ["the SEPP that initiated N32-c is the HTTP client of the session"], deeds := ["uses the keys and the IV salts whose labels start with reverse"] }]

/-- When the initiator of N32-c is the client of the HTTP session, the keys are those of the labels that begin with parallel; when the responder is, those that begin with reverse. -/
abbrev labelsFollowTheClient : Rule (SecurityStep "chooses the keys and the IV salts of an HTTP session on N32-f") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase labelsFollowTheClientCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the SEPP that initiated N32-c is the HTTP client of the session", true)], deed := "uses the keys and the IV salts whose labels start with parallel", done := true }
  broken := { roles := ["SEPP"], facts := [("the SEPP that initiated N32-c is the HTTP client of the session", true)], deed := "uses the keys and the IV salts whose labels start with parallel", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def labelsFollowTheClient.watch : Watch labelsFollowTheClient where read := onOccasion "chooses the keys and the IV salts of an HTTP session on N32-f" labelsFollowTheClientCases

def otherLabelsAreNotUsedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the SEPP that initiated N32-c is the HTTP client of the session"], deeds := ["uses the keys and the IV salts whose labels start with reverse"] },
   { who := ["SEPP"], no := ["the SEPP that initiated N32-c is the HTTP client of the session"], deeds := ["uses the keys and the IV salts whose labels start with parallel"] }]

/-- Neither is used in the session of the other. -/
abbrev otherLabelsAreNotUsed : Rule (SecurityStep "chooses the keys and the IV salts of an HTTP session on N32-f") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase otherLabelsAreNotUsedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the SEPP that initiated N32-c is the HTTP client of the session", true)], deed := "uses the keys and the IV salts whose labels start with reverse", done := false }
  broken := { roles := ["SEPP"], facts := [("the SEPP that initiated N32-c is the HTTP client of the session", true)], deed := "uses the keys and the IV salts whose labels start with reverse", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherLabelsAreNotUsed.watch : Watch otherLabelsAreNotUsed where read := onOccasion "chooses the keys and the IV salts of an HTTP session on N32-f" otherLabelsAreNotUsedCases

def reusedSecretNeedsANewContextCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["generates a new and unique N32-f context ID"] }]

/-- For several HTTP sessions, or a new one after the stream identifiers ran out, a new and unique N32-f context ID is made. -/
abbrev reusedSecretNeedsANewContext : Rule (SecurityStep "reuses an exported master secret for a further HTTP session") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase reusedSecretNeedsANewContextCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "generates a new and unique N32-f context ID", done := true }
  broken := { roles := ["SEPP"], deed := "generates a new and unique N32-f context ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reusedSecretNeedsANewContext.watch : Watch reusedSecretNeedsANewContext where read := onOccasion "reuses an exported master secret for a further HTTP session" reusedSecretNeedsANewContextCases

def countersAreKeptCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["uses an unsigned 32-bit integer as counter", "starts the counter at zero", "increments the counter for each invocation of the encryption", "maintains a different counter for each IV salt"] }]

/-- A counter is an integer of 32 bits without sign that starts at zero and goes up with each encryption. Each IV salt has its own. -/
abbrev countersAreKept : Rule (SecurityStep "keeps the sequence counters of the nonces") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase countersAreKeptCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "uses an unsigned 32-bit integer as counter", done := true }
  broken := { roles := ["SEPP"], deed := "uses an unsigned 32-bit integer as counter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countersAreKept.watch : Watch countersAreKept where read := onOccasion "keeps the sequence counters of the nonces" countersAreKeptCases

/-! ## Modifications by intermediaries (33.501 13.2.4.5, 13.2.4.6) -/

def intermediaryMayModifyCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], so := ["the modification policy allows the change", "it is the intermediary of the cSEPP or that of the pSEPP"], deeds := ["modifies the message"] }]

/-- An intermediary can change the message within the modification policy, by operations that it appends. -/
abbrev intermediaryMayModify : Rule (SecurityStep "passes on a PRINS message to the next hop") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.4.1"⟩]
  strength := .may
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase intermediaryMayModifyCases
  demands x := x.done = true
  respected := { roles := ["Roaming Intermediary"], facts := [("the modification policy allows the change", true), ("it is the intermediary of the cSEPP or that of the pSEPP", true)], deed := "modifies the message", done := true }
  broken := { roles := ["Roaming Intermediary"], facts := [("the modification policy allows the change", true), ("it is the intermediary of the cSEPP or that of the pSEPP", true)], deed := "modifies the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediaryMayModify.watch : Watch intermediaryMayModify where read := onOccasion "passes on a PRINS message to the next hop" intermediaryMayModifyCases

def modificationsFollowThePolicyCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], no := ["the modification policy allows the change"], deeds := ["modifies the message"] }]

/-- It changes nothing that the policy does not allow. -/
abbrev modificationsFollowThePolicy : Rule (SecurityStep "passes on a PRINS message to the next hop") where
  sources := [⟨"33.501", "13.2.4.1"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase modificationsFollowThePolicyCases
  demands x := x.done = false
  respected := { roles := ["Roaming Intermediary"], facts := [("the modification policy allows the change", false)], deed := "modifies the message", done := false }
  broken := { roles := ["Roaming Intermediary"], facts := [("the modification policy allows the change", false)], deed := "modifies the message", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationsFollowThePolicy.watch : Watch modificationsFollowThePolicy where read := onOccasion "passes on a PRINS message to the next hop" modificationsFollowThePolicyCases

def onlyTwoIntermediariesModifyCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], no := ["it is the intermediary of the cSEPP or that of the pSEPP"], deeds := ["modifies the message"] }]

/-- At most two intermediaries, that of the cSEPP and that of the pSEPP, are able to change a message. -/
abbrev onlyTwoIntermediariesModify : Rule (SecurityStep "passes on a PRINS message to the next hop") where
  sources := [⟨"33.501", "13.2.4.5.2"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase onlyTwoIntermediariesModifyCases
  demands x := x.done = false
  respected := { roles := ["Roaming Intermediary"], facts := [("it is the intermediary of the cSEPP or that of the pSEPP", false)], deed := "modifies the message", done := false }
  broken := { roles := ["Roaming Intermediary"], facts := [("it is the intermediary of the cSEPP or that of the pSEPP", false)], deed := "modifies the message", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTwoIntermediariesModify.watch : Watch onlyTwoIntermediariesModify where read := onOccasion "passes on a PRINS message to the next hop" onlyTwoIntermediariesModifyCases

def intermediariesHaveTheirOrderCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], so := ["the message goes from the cSEPP to the pSEPP", "it is the intermediary of the cSEPP"], deeds := ["acts as the first intermediary"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["the message goes from the cSEPP to the pSEPP", "it is the intermediary of the pSEPP"], deeds := ["acts as the second intermediary"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the intermediary of the cSEPP"], no := ["the message goes from the cSEPP to the pSEPP"], deeds := ["acts as the second intermediary"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the intermediary of the pSEPP"], no := ["the message goes from the cSEPP to the pSEPP"], deeds := ["acts as the first intermediary"] }]

/-- From the cSEPP to the pSEPP, the intermediary of the cSEPP is the first and that of the pSEPP the second; the other way, it is the reverse. Others on the path only pass the message on, and have no rank. -/
abbrev intermediariesHaveTheirOrder : Rule (SecurityStep "passes on a PRINS message to the next hop") where
  sources := [⟨"33.501", "13.2.4.5.2"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase intermediariesHaveTheirOrderCases
  demands x := x.done = true
  respected := { roles := ["Roaming Intermediary"], facts := [("the message goes from the cSEPP to the pSEPP", true), ("it is the intermediary of the cSEPP", true)], deed := "acts as the first intermediary", done := true }
  broken := { roles := ["Roaming Intermediary"], facts := [("the message goes from the cSEPP to the pSEPP", true), ("it is the intermediary of the cSEPP", true)], deed := "acts as the first intermediary", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediariesHaveTheirOrder.watch : Watch intermediariesHaveTheirOrder where read := onOccasion "passes on a PRINS message to the next hop" intermediariesHaveTheirOrderCases

def encryptedElementsStayInPlaceCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], deeds := ["inserts at a different location an element that requires encryption"] }]

/-- Whatever the policy says, an element that needs encryption is not inserted at another place of the object. -/
abbrev encryptedElementsStayInPlace : Rule (SecurityStep "passes on a PRINS message to the next hop") where
  sources := [⟨"33.501", "13.2.3.4"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase encryptedElementsStayInPlaceCases
  demands x := x.done = false
  respected := { roles := ["Roaming Intermediary"], deed := "inserts at a different location an element that requires encryption", done := false }
  broken := { roles := ["Roaming Intermediary"], deed := "inserts at a different location an element that requires encryption", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encryptedElementsStayInPlace.watch : Watch encryptedElementsStayInPlace where read := onOccasion "passes on a PRINS message to the next hop" encryptedElementsStayInPlaceCases

def firstIntermediaryRecordsItsChangesCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the first intermediary of the message"], deeds := ["parses the clear part of the message", "determines which changes are required"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the first intermediary of the message", "a modification of its own is required"], deeds := ["describes its changes in an operations JSON patch against the message received"] }]

/-- The first intermediary parses the clear part, finds which changes are needed, and writes them as a JSON patch of RFC 6902 that leads from the message received to the one wanted. -/
abbrev firstIntermediaryRecordsItsChanges : Rule (SecurityStep "passes on a PRINS message to the next hop") where
  sources := [⟨"33.501", "13.2.4.1"⟩, ⟨"33.501", "13.2.4.5.1"⟩, ⟨"33.501", "13.2.4.5.2"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase firstIntermediaryRecordsItsChangesCases
  demands x := x.done = true
  respected := { roles := ["Roaming Intermediary"], facts := [("it is the first intermediary of the message", true)], deed := "parses the clear part of the message", done := true }
  broken := { roles := ["Roaming Intermediary"], facts := [("it is the first intermediary of the message", true)], deed := "parses the clear part of the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstIntermediaryRecordsItsChanges.watch : Watch firstIntermediaryRecordsItsChanges where read := onOccasion "passes on a PRINS message to the next hop" firstIntermediaryRecordsItsChangesCases

def secondIntermediaryBuildsOnTheFirstCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the second intermediary of the message"], deeds := ["parses the clear part of the message", "applies the JSON patch of the first intermediary", "determines which further changes are required"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the second intermediary of the message", "a modification of its own is required"], deeds := ["describes its changes in an additional JSON patch against the result of the first patch"] }]

/-- The second one applies the patch of the first, finds what else is needed, and writes it as another patch against the result. -/
abbrev secondIntermediaryBuildsOnTheFirst : Rule (SecurityStep "passes on a PRINS message to the next hop") where
  sources := [⟨"33.501", "13.2.4.5.2"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase secondIntermediaryBuildsOnTheFirstCases
  demands x := x.done = true
  respected := { roles := ["Roaming Intermediary"], facts := [("it is the second intermediary of the message", true)], deed := "parses the clear part of the message", done := true }
  broken := { roles := ["Roaming Intermediary"], facts := [("it is the second intermediary of the message", true)], deed := "parses the clear part of the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondIntermediaryBuildsOnTheFirst.watch : Watch secondIntermediaryBuildsOnTheFirst where read := onOccasion "passes on a PRINS message to the next hop" secondIntermediaryBuildsOnTheFirstCases

def recordIsMadeInEveryCaseCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the first intermediary of the message"], deeds := ["creates a modifiedDataToIntegrityProtect object", "includes its own identity in this object", "copies the JWE authentication tag of the sending SEPP into this object"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the second intermediary of the message"], deeds := ["creates a modifiedDataToIntegrityProtect object", "includes its own identity in this object", "copies the JWE authentication tag of the sending SEPP into this object"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the first intermediary of the message"], no := ["a modification of its own is required"], deeds := ["sets the operations of this object to null"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the second intermediary of the message"], no := ["a modification of its own is required"], deeds := ["sets the operations of this object to null"] }]

/-- Each of the two makes a record with its operations, which are null without a change, its identity, and the tag of the JWE object of the sending SEPP. -/
abbrev recordIsMadeInEveryCase : Rule (SecurityStep "passes on a PRINS message to the next hop") where
  sources := [⟨"33.501", "13.2.4.5.1"⟩, ⟨"33.501", "13.2.4.5.2"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase recordIsMadeInEveryCaseCases
  demands x := x.done = true
  respected := { roles := ["Roaming Intermediary"], facts := [("it is the first intermediary of the message", true)], deed := "creates a modifiedDataToIntegrityProtect object", done := true }
  broken := { roles := ["Roaming Intermediary"], facts := [("it is the first intermediary of the message", true)], deed := "creates a modifiedDataToIntegrityProtect object", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recordIsMadeInEveryCase.watch : Watch recordIsMadeInEveryCase where read := onOccasion "passes on a PRINS message to the next hop" recordIsMadeInEveryCaseCases

def recordIsSignedAndAppendedCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the first intermediary of the message"], deeds := ["makes a JWS object of its modifiedDataToIntegrityProtect object", "appends the JWS object to the payload of the message"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the second intermediary of the message"], deeds := ["makes a JWS object of its modifiedDataToIntegrityProtect object", "appends the JWS object to the payload of the message"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the first intermediary of the message"], deeds := ["sends the message to the next hop"] },
   { who := ["Roaming Intermediary", "Roaming Hub"], so := ["it is the second intermediary of the message"], deeds := ["sends the message to the receiving SEPP"] }]

/-- It signs the record by JWS and appends the result to the payload. The first sends the message to the next hop, the second to the receiving SEPP. -/
abbrev recordIsSignedAndAppended : Rule (SecurityStep "passes on a PRINS message to the next hop") where
  sources := [⟨"33.501", "13.2.4.1"⟩, ⟨"33.501", "13.2.4.5.2"⟩, ⟨"33.501", "13.2.4.6"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase recordIsSignedAndAppendedCases
  demands x := x.done = true
  respected := { roles := ["Roaming Intermediary"], facts := [("it is the first intermediary of the message", true)], deed := "makes a JWS object of its modifiedDataToIntegrityProtect object", done := true }
  broken := { roles := ["Roaming Intermediary"], facts := [("it is the first intermediary of the message", true)], deed := "makes a JWS object of its modifiedDataToIntegrityProtect object", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recordIsSignedAndAppended.watch : Watch recordIsSignedAndAppended where read := onOccasion "passes on a PRINS message to the next hop" recordIsSignedAndAppendedCases

def signatureHasItsFormCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], deeds := ["uses JWS of RFC 7515 on its modifiedDataToIntegrityProtect object", "uses its private key for the signature", "writes it in the Flattened JWS JSON Serialization", "indicates the signature algorithm in the alg parameter"] }]

/-- The signature is by JWS of RFC 7515 with the private key of the provider, over the record, in the flattened JSON serialization; alg tells the algorithm. -/
abbrev signatureHasItsForm : Rule (SecurityStep "signs its record of modifications with JWS") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.4.6"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase signatureHasItsFormCases
  demands x := x.done = true
  respected := { roles := ["Roaming Intermediary"], deed := "uses JWS of RFC 7515 on its modifiedDataToIntegrityProtect object", done := true }
  broken := { roles := ["Roaming Intermediary"], deed := "uses JWS of RFC 7515 on its modifiedDataToIntegrityProtect object", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signatureHasItsForm.watch : Watch signatureHasItsForm where read := onOccasion "signs its record of modifications with JWS" signatureHasItsFormCases

def signatureFollowsItsProfileCases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], deeds := ["follows the JWS profile of 33.210"] }]

/-- It keeps to the JWS profile of 33.210. -/
abbrev signatureFollowsItsProfile : Rule (SecurityStep "signs its record of modifications with JWS") where
  sources := [⟨"33.501", "13.2.4.6"⟩, ⟨"33.501", "13.2.4.9"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase signatureFollowsItsProfileCases
  demands x := x.done = true
  respected := { roles := ["Roaming Intermediary"], deed := "follows the JWS profile of 33.210", done := true }
  broken := { roles := ["Roaming Intermediary"], deed := "follows the JWS profile of 33.210", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signatureFollowsItsProfile.watch : Watch signatureFollowsItsProfile where read := onOccasion "signs its record of modifications with JWS" signatureFollowsItsProfileCases

def signatureIsEs256Cases : List SecurityCase :=
  [{ who := ["Roaming Intermediary", "Roaming Hub"], deeds := ["uses another algorithm than ES256"] }]

/-- No other algorithm than ES256 is used. -/
abbrev signatureIsEs256 : Rule (SecurityStep "signs its record of modifications with JWS") where
  sources := [⟨"33.501", "13.2.4.9"⟩]
  strength := .must
  actors := ["Roaming Intermediary", "Roaming Hub"]
  applies x := x.inCase signatureIsEs256Cases
  demands x := x.done = false
  respected := { roles := ["Roaming Intermediary"], deed := "uses another algorithm than ES256", done := false }
  broken := { roles := ["Roaming Intermediary"], deed := "uses another algorithm than ES256", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signatureIsEs256.watch : Watch signatureIsEs256 where read := onOccasion "signs its record of modifications with JWS" signatureIsEs256Cases

def hubErrorHasItsElementsCases : List SecurityCase :=
  [{ who := ["Roaming Hub"], deeds := ["applies clause 13.2.4.5.2", "inserts a reformattedData element with the metadata", "has the N32-f message ID in the metadata", "has the N32-f context ID in the metadata", "bases its patches on this reformattedData element"] }]

/-- A hub that makes an error message does as 13.2.4.5.2 says, inserts a reformattedData with nothing but the metadata, and bases its patches on that. The metadata are the N32-f message ID and the N32-f context ID. -/
abbrev hubErrorHasItsElements : Rule (SecurityStep "originates an error message on N32-f") where
  sources := [⟨"33.501", "13.2.4.5.2a"⟩]
  strength := .must
  actors := ["Roaming Hub"]
  applies x := x.inCase hubErrorHasItsElementsCases
  demands x := x.done = true
  respected := { roles := ["Roaming Hub"], deed := "applies clause 13.2.4.5.2", done := true }
  broken := { roles := ["Roaming Hub"], deed := "applies clause 13.2.4.5.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hubErrorHasItsElements.watch : Watch hubErrorHasItsElements where read := onOccasion "originates an error message on N32-f" hubErrorHasItsElementsCases

def hubErrorHasNothingElseCases : List SecurityCase :=
  [{ who := ["Roaming Hub"], deeds := ["includes in reformattedData anything else than these metadata"] }]

/-- This element has nothing beyond these metadata. -/
abbrev hubErrorHasNothingElse : Rule (SecurityStep "originates an error message on N32-f") where
  sources := [⟨"33.501", "13.2.4.5.2a"⟩]
  strength := .must
  actors := ["Roaming Hub"]
  applies x := x.inCase hubErrorHasNothingElseCases
  demands x := x.done = false
  respected := { roles := ["Roaming Hub"], deed := "includes in reformattedData anything else than these metadata", done := false }
  broken := { roles := ["Roaming Hub"], deed := "includes in reformattedData anything else than these metadata", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hubErrorHasNothingElse.watch : Watch hubErrorHasNothingElse where read := onOccasion "originates an error message on N32-f" hubErrorHasNothingElseCases

/-! ## Verification by the receiving SEPP (33.501 13.2.4.7) -/

def hubErrorIsRecognizedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["determines from reformattedData whether a Roaming Hub generated the message as an error"] }]

/-- The element reformattedData shows the SEPP whether a hub made the message to report an error. -/
abbrev hubErrorIsRecognized : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.7"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase hubErrorIsRecognizedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "determines from reformattedData whether a Roaming Hub generated the message as an error", done := true }
  broken := { roles := ["SEPP"], deed := "determines from reformattedData whether a Roaming Hub generated the message as an error", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hubErrorIsRecognized.watch : Watch hubErrorIsRecognized where read := onOccasion "receives a PRINS message" hubErrorIsRecognizedCases

def contextGivesTheKeyCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["uses the N32-f context ID to apply the correct key and parameters"] }]

/-- The N32-f context ID of the message leads to the key and the parameters. -/
abbrev contextGivesTheKey : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase contextGivesTheKeyCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", false)], deed := "uses the N32-f context ID to apply the correct key and parameters", done := true }
  broken := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", false)], deed := "uses the N32-f context ID to apply the correct key and parameters", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextGivesTheKey.watch : Watch contextGivesTheKey where read := onOccasion "receives a PRINS message" contextGivesTheKeyCases

def messageIsDecryptedCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["decrypts the JWE ciphertext with the shared session key and the parameters of the JWE object", "checks the integrity and authenticity of both parts by the JWE authentication tag"] }]

/-- The SEPP decrypts the ciphertext with the session key, the IV, the additional data and the tag of the object, and checks by the tag that both parts are whole and authentic. -/
abbrev messageIsDecrypted : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.4.7"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase messageIsDecryptedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", false)], deed := "decrypts the JWE ciphertext with the shared session key and the parameters of the JWE object", done := true }
  broken := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", false)], deed := "decrypts the JWE ciphertext with the shared session key and the parameters of the JWE object", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageIsDecrypted.watch : Watch messageIsDecrypted where read := onOccasion "receives a PRINS message" messageIsDecryptedCases

def wrongTagGivesNoPlaintextCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["the message is an error message generated by a Roaming Hub", "the JWE authentication tag is correct"], deeds := ["obtains the decrypted plaintext"] }]

/-- With a wrong tag there is no plaintext. -/
abbrev wrongTagGivesNoPlaintext : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.7"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase wrongTagGivesNoPlaintextCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", false), ("the JWE authentication tag is correct", false)], deed := "obtains the decrypted plaintext", done := false }
  broken := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", false), ("the JWE authentication tag is correct", false)], deed := "obtains the decrypted plaintext", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongTagGivesNoPlaintext.watch : Watch wrongTagGivesNoPlaintext where read := onOccasion "receives a PRINS message" wrongTagGivesNoPlaintextCases

def valuesArePutBackCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the JWE authentication tag is correct"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["replaces the references in the clear part by the decrypted values"] }]

/-- With a right tag, the decrypted values take the places of their references in the clear part. -/
abbrev valuesArePutBack : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.4.7"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase valuesArePutBackCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "replaces the references in the clear part by the decrypted values", done := true }
  broken := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "replaces the references in the clear part by the decrypted values", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesArePutBack.watch : Watch valuesArePutBack where read := onOccasion "receives a PRINS message" valuesArePutBackCases

def signaturesAreVerifiedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the JWE authentication tag is correct", "the message has modifications by Roaming Intermediaries"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["verifies the JWS signatures of the intermediaries", "uses the public key or certificate received over N32-c for the intermediary or configured for the peer SEPP", "checks that the key or certificate of the signer matches the provider in the authorizedIPX ID"] }]

/-- Then it verifies the signature of each modification, with the public key or certificate in the list that came over N32-c, or with one configured for this peer. It checks by that list that the signer is the intermediary that the sending SEPP authorized. -/
abbrev signaturesAreVerified : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.4.7"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase signaturesAreVerifiedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message has modifications by Roaming Intermediaries", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "verifies the JWS signatures of the intermediaries", done := true }
  broken := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message has modifications by Roaming Intermediaries", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "verifies the JWS signatures of the intermediaries", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signaturesAreVerified.watch : Watch signaturesAreVerified where read := onOccasion "receives a PRINS message" signaturesAreVerifiedCases

def onlyEs256IsAcceptedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has modifications by Roaming Intermediaries"], deeds := ["accepts a JWS signature of another algorithm than ES256"] }]

/-- The profile of 33.210 with ES256 alone binds the SEPP too: it accepts no signature of another algorithm. -/
abbrev onlyEs256IsAccepted : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.9"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase onlyEs256IsAcceptedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the message has modifications by Roaming Intermediaries", true)], deed := "accepts a JWS signature of another algorithm than ES256", done := false }
  broken := { roles := ["SEPP"], facts := [("the message has modifications by Roaming Intermediaries", true)], deed := "accepts a JWS signature of another algorithm than ES256", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyEs256IsAccepted.watch : Watch onlyEs256IsAccepted where read := onOccasion "receives a PRINS message" onlyEs256IsAcceptedCases

def modificationsAreHeldAgainstThePoliciesCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the JWE authentication tag is correct", "the message has modifications by Roaming Intermediaries"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["checks that the modification policies permit the modifications", "uses the policy received over N32-c for the intermediary of the sending SEPP", "uses the policy configured in itself for its own intermediary"] }]

/-- It checks that the policies permit what was changed: for the intermediary of the sending side, the policy received over N32-c; for its own, the one configured in itself. -/
abbrev modificationsAreHeldAgainstThePolicies : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.1"⟩, ⟨"33.501", "13.2.4.7"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase modificationsAreHeldAgainstThePoliciesCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message has modifications by Roaming Intermediaries", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "checks that the modification policies permit the modifications", done := true }
  broken := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message has modifications by Roaming Intermediaries", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "checks that the modification policies permit the modifications", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationsAreHeldAgainstThePolicies.watch : Watch modificationsAreHeldAgainstThePolicies where read := onOccasion "receives a PRINS message" modificationsAreHeldAgainstThePoliciesCases

def permittedPatchesAreAppliedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the JWE authentication tag is correct", "the message has modifications by Roaming Intermediaries", "the modification policies permit the modifications"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["applies the patches in order", "performs plausibility checks", "creates the HTTP message from the patched clear part"] }]

/-- If so, it applies the patches in their order, makes checks of plausibility, and builds the HTTP message from the result. -/
abbrev permittedPatchesAreApplied : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.4.1"⟩, ⟨"33.501", "13.2.4.7"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase permittedPatchesAreAppliedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message has modifications by Roaming Intermediaries", true), ("the modification policies permit the modifications", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "applies the patches in order", done := true }
  broken := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message has modifications by Roaming Intermediaries", true), ("the modification policies permit the modifications", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "applies the patches in order", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def permittedPatchesAreApplied.watch : Watch permittedPatchesAreApplied where read := onOccasion "receives a PRINS message" permittedPatchesAreAppliedCases

def forbiddenPatchesAreNotAppliedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has modifications by Roaming Intermediaries"], no := ["the message is an error message generated by a Roaming Hub", "the modification policies permit the modifications"], deeds := ["applies the patches in order"] }]

/-- Patches that they do not permit are not applied. -/
abbrev forbiddenPatchesAreNotApplied : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.1"⟩, ⟨"33.501", "13.2.4.7"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase forbiddenPatchesAreNotAppliedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the message has modifications by Roaming Intermediaries", true), ("the message is an error message generated by a Roaming Hub", false), ("the modification policies permit the modifications", false)], deed := "applies the patches in order", done := false }
  broken := { roles := ["SEPP"], facts := [("the message has modifications by Roaming Intermediaries", true), ("the message is an error message generated by a Roaming Hub", false), ("the modification policies permit the modifications", false)], deed := "applies the patches in order", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenPatchesAreNotApplied.watch : Watch forbiddenPatchesAreNotApplied where read := onOccasion "receives a PRINS message" forbiddenPatchesAreNotAppliedCases

def basicRulesAlwaysHoldCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["applies the basic validation rules of 13.2.3.4", "verifies that no encrypted element was moved or copied to a location that would be reflected without encryption"] }]

/-- Whatever policies were exchanged, the SEPP applies the basic rules: it verifies that no intermediary moved or copied an encrypted element to a place from which the producer would send it back in clear. -/
abbrev basicRulesAlwaysHold : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.3.4"⟩, ⟨"33.501", "13.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase basicRulesAlwaysHoldCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", false)], deed := "applies the basic validation rules of 13.2.3.4", done := true }
  broken := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", false)], deed := "applies the basic validation rules of 13.2.3.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def basicRulesAlwaysHold.watch : Watch basicRulesAlwaysHold where read := onOccasion "receives a PRINS message" basicRulesAlwaysHoldCases

def plmnOfTheMessageIsVerifiedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has a PLMN-ID in its headers or JSON elements"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["verifies that the PLMN-ID matches the one of the N32-f context"] }]

/-- A PLMN-ID in the message is that of the N32-f context: the SEPP verifies it. -/
abbrev plmnOfTheMessageIsVerified : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.7"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase plmnOfTheMessageIsVerifiedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message has a PLMN-ID in its headers or JSON elements", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "verifies that the PLMN-ID matches the one of the N32-f context", done := true }
  broken := { roles := ["SEPP"], facts := [("the message has a PLMN-ID in its headers or JSON elements", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "verifies that the PLMN-ID matches the one of the N32-f context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnOfTheMessageIsVerified.watch : Watch plmnOfTheMessageIsVerified where read := onOccasion "receives a PRINS message" plmnOfTheMessageIsVerifiedCases

def plmnIsHeldAgainstTheAnchorCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has a PLMN-ID in its headers or JSON elements", "there is a TLS VPN"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["verifies that the PLMN-ID matches the one of the trust anchor of the TLS VPN"] },
   { who := ["SEPP"], so := ["the message has a PLMN-ID in its headers or JSON elements", "the PLMN-ID does not match"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["logs the event"] }]

/-- It also compares it with the trust anchor chosen for the TLS VPN, when there is one, and logs a mismatch. -/
abbrev plmnIsHeldAgainstTheAnchor : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.7"⟩]
  strength := .should
  actors := ["SEPP"]
  applies x := x.inCase plmnIsHeldAgainstTheAnchorCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message has a PLMN-ID in its headers or JSON elements", true), ("there is a TLS VPN", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "verifies that the PLMN-ID matches the one of the trust anchor of the TLS VPN", done := true }
  broken := { roles := ["SEPP"], facts := [("the message has a PLMN-ID in its headers or JSON elements", true), ("there is a TLS VPN", true), ("the message is an error message generated by a Roaming Hub", false)], deed := "verifies that the PLMN-ID matches the one of the trust anchor of the TLS VPN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnIsHeldAgainstTheAnchor.watch : Watch plmnIsHeldAgainstTheAnchor where read := onOccasion "receives a PRINS message" plmnIsHeldAgainstTheAnchorCases

def messageIsDeliveredCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the JWE authentication tag is correct"], no := ["the message is an error message generated by a Roaming Hub", "the message has modifications by Roaming Intermediaries"], deeds := ["re-assembles the full HTTP message from the clear part", "sends the HTTP message to the NF of its network"] },
   { who := ["SEPP"], so := ["the JWE authentication tag is correct", "the message has modifications by Roaming Intermediaries", "the modification policies permit the modifications"], no := ["the message is an error message generated by a Roaming Hub"], deeds := ["re-assembles the full HTTP message from the clear part", "sends the HTTP message to the NF of its network"] }]

/-- The SEPP puts the whole HTTP message together again and sends it to the function of its network. -/
abbrev messageIsDelivered : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase messageIsDeliveredCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message is an error message generated by a Roaming Hub", false), ("the message has modifications by Roaming Intermediaries", false)], deed := "re-assembles the full HTTP message from the clear part", done := true }
  broken := { roles := ["SEPP"], facts := [("the JWE authentication tag is correct", true), ("the message is an error message generated by a Roaming Hub", false), ("the message has modifications by Roaming Intermediaries", false)], deed := "re-assembles the full HTTP message from the clear part", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageIsDelivered.watch : Watch messageIsDelivered where read := onOccasion "receives a PRINS message" messageIsDeliveredCases

def hubErrorIsVerifiedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message is an error message generated by a Roaming Hub"], deeds := ["checks that the key or certificate of the signer matches the adjacent Roaming Hub", "determines the message in error by the N32-f message ID"] }]

/-- For an error made by a hub, the SEPP checks that the key or certificate of the signature is that of the hub next to it, and finds by the message ID which message was in error. -/
abbrev hubErrorIsVerified : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.7"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase hubErrorIsVerifiedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", true)], deed := "checks that the key or certificate of the signer matches the adjacent Roaming Hub", done := true }
  broken := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", true)], deed := "checks that the key or certificate of the signer matches the adjacent Roaming Hub", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hubErrorIsVerified.watch : Watch hubErrorIsVerified where read := onOccasion "receives a PRINS message" hubErrorIsVerifiedCases

def requestMayBeSentAgainCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message is an error message generated by a Roaming Hub", "the Roaming Hub requires a modified request", "the policy of the operator allows the modification"], deeds := ["modifies the request", "resends the modified request"] }]

/-- If the error says that the hub needs another form of the request, the SEPP can change it, where the policy of the operator allows this, and send it again. -/
abbrev requestMayBeSentAgain : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.7"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase requestMayBeSentAgainCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", true), ("the Roaming Hub requires a modified request", true), ("the policy of the operator allows the modification", true)], deed := "modifies the request", done := true }
  broken := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", true), ("the Roaming Hub requires a modified request", true), ("the policy of the operator allows the modification", true)], deed := "modifies the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayBeSentAgain.watch : Watch requestMayBeSentAgain where read := onOccasion "receives a PRINS message" requestMayBeSentAgainCases

def requestChangesWithThePolicyOnlyCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message is an error message generated by a Roaming Hub", "the Roaming Hub requires a modified request"], no := ["the policy of the operator allows the modification"], deeds := ["modifies the request"] }]

/-- It does not change the request against that policy. -/
abbrev requestChangesWithThePolicyOnly : Rule (SecurityStep "receives a PRINS message") where
  sources := [⟨"33.501", "13.2.4.7"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase requestChangesWithThePolicyOnlyCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", true), ("the Roaming Hub requires a modified request", true), ("the policy of the operator allows the modification", false)], deed := "modifies the request", done := false }
  broken := { roles := ["SEPP"], facts := [("the message is an error message generated by a Roaming Hub", true), ("the Roaming Hub requires a modified request", true), ("the policy of the operator allows the modification", false)], deed := "modifies the request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestChangesWithThePolicyOnly.watch : Watch requestChangesWithThePolicyOnly where read := onOccasion "receives a PRINS message" requestChangesWithThePolicyOnlyCases

end FiveG.Security
