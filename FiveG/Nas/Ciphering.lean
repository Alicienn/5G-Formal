import FiveG.Nas.CommonReading

/-! Ciphering of NAS signalling messages, protection of initial NAS messages and of NAS IEs (24.501 4.4.5 to 4.4.7). -/
namespace FiveG.Nas

/-! ## Ciphering -/

def nullCipheringWhenOffCases : List StepCase :=
  [([noCipheringConfigured], [], [indicatesNullCiphering])]
/-- A network configured to work without ciphering has the AMF indicate 5G-EA0 in the current context of every UE. -/
abbrev nullCipheringWhenOff : Rule (Step choosesAlgorithms) where
  sources := [⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nullCipheringWhenOffCases
  demands x := x.done = true
  respected := { facts := [(noCipheringConfigured, true)], deed := indicatesNullCiphering, done := true }
  broken := { facts := [(noCipheringConfigured, true)], deed := indicatesNullCiphering, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullCipheringWhenOff.watch : Watch nullCipheringWhenOff where read := networkSteps choosesAlgorithms

def initialAsIn446Cases : List StepCase :=
  [([], [], [handlesAsIn "4.4.6"])]
/-- Establishing a new N1 NAS signalling connection, the UE protects the initial NAS message as 4.4.6 says. -/
abbrev initialAsIn446 : Rule (Step sendsInitialMessage) where
  sources := [⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase initialAsIn446Cases
  demands x := x.done = true
  respected := { facts := [], deed := handlesAsIn "4.4.6", done := true }
  broken := { facts := [], deed := handlesAsIn "4.4.6", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialAsIn446.watch : Watch initialAsIn446 where read := ueSteps sendsInitialMessage

def startsCipheringWithExchangeCases : List StepCase :=
  [([], [], [startsCiphering])]
/-- The UE and the AMF start ciphering and deciphering NAS messages when the secure exchange of NAS messages is set up for the N1 NAS signalling connection, the AMF as 4.4.2.5 says. -/
abbrev startsCipheringWithExchange : Rule (Step secureExchangeStarts) where
  sources := [⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase startsCipheringWithExchangeCases
  demands x := x.done = true
  respected := { facts := [], deed := startsCiphering, done := true }
  broken := { facts := [], deed := startsCiphering, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsCipheringWithExchange.watch : Watch startsCipheringWithExchange where read := fun es => ueSteps secureExchangeStarts .whole es ++ networkSteps secureExchangeStarts .whole es

def ciphersPlainPartCases : List StepCase :=
  [([toBeCiphered], [initialMessage], [ciphersFromOctet8])]
/-- A message to be sent ciphered that is not an initial NAS message has its plain 5GS NAS message part, octet 8 and all that follows, ciphered with the algorithm of the current context. -/
abbrev ciphersPlainPart : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase ciphersPlainPartCases
  demands x := x.done = true
  respected := { facts := [(toBeCiphered, true), (initialMessage, false)], deed := ciphersFromOctet8, done := true }
  broken := { facts := [(toBeCiphered, true), (initialMessage, false)], deed := ciphersFromOctet8, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ciphersPlainPart.watch : Watch ciphersPlainPart where read := fun es => ueSteps sendsNasMessage .whole es ++ networkSteps sendsNasMessage .whole es

def discardsUncipheredCases : List StepCase :=
  [([cipheringStarted, unduly], [], [discardsMessage])]
/-- Once ciphering has started, the receiver discards an unciphered NAS message that should have been ciphered. -/
abbrev discardsUnciphered : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase discardsUncipheredCases
  demands x := x.done = true
  respected := { facts := [(cipheringStarted, true), (unduly, true)], deed := discardsMessage, done := true }
  broken := { facts := [(cipheringStarted, true), (unduly, true)], deed := discardsMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsUnciphered.watch : Watch discardsUnciphered where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

/-! ## Initial NAS messages -/

def cleartextWithoutContextCases : List StepCase :=
  [([messageIs registrationRequestName], [hasValidContext], [sendsOnlyCleartext]),
   ([usesNullCiphering, otherPlmnSelected], [], [sendsOnlyCleartext, overNewAccess])]
/-- A UE without a valid context sends a REGISTRATION REQUEST with cleartext IEs only; so does a UE with 5G-EA0 selected that selects over one access a PLMN other than the registered one and its equivalents, over the access of that PLMN. -/
abbrev cleartextWithoutContext : Rule (Step sendsInitialMessage) where
  sources := [⟨"24.501", "4.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase cleartextWithoutContextCases
  demands x := x.done = true
  respected := { facts := [(messageIs registrationRequestName, true), (hasValidContext, false)], deed := sendsOnlyCleartext, done := true }
  broken := { facts := [(messageIs registrationRequestName, true), (hasValidContext, false)], deed := sendsOnlyCleartext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cleartextWithoutContext.watch : Watch cleartextWithoutContext where read := ueSteps sendsInitialMessage

def containerCarriesNonCleartextCases : List StepCase :=
  [([hasValidContext, needsNonCleartext, messageIs registrationRequestName], [], [containsWhole, ciphersValueOf messageContainer, sendsCleartextWith messageContainer]),
   ([hasValidContext, needsNonCleartext, messageIs deregistrationRequestKind], [], [containsWhole, ciphersValueOf messageContainer, sendsCleartextWith messageContainer]),
   ([hasValidContext, needsNonCleartext, messageIs serviceRequestName], [], [containsWhole, ciphersValueOf messageContainer, sendsCleartextWith messageContainer]),
   ([hasValidContext, needsNonCleartext, messageIs controlPlaneRequestName, onlySmallData], [], [ciphersValueOf smallDataContainer, sendsCleartextWith smallDataContainer]),
   ([hasValidContext, needsNonCleartext, messageIs controlPlaneRequestName], [onlySmallData], [containsNonCleartext, ciphersValueOf messageContainer, sendsCleartextWith messageContainer])]
/-- A UE with a valid context that needs to send non-cleartext IEs in a REGISTRATION REQUEST, DEREGISTRATION REQUEST or SERVICE REQUEST puts the entire message in the NAS message container IE, ciphers its value part and sends the cleartext IEs with it; in a CONTROL PLANE SERVICE REQUEST, it ciphers the value part of the CIoT small data container IE if this is the only non-cleartext IE, and sends the cleartext IEs with it, otherwise it puts the non-cleartext IEs in the NAS message container IE, ciphers its value part, and sends the cleartext IEs with it. -/
abbrev containerCarriesNonCleartext : Rule (Step sendsInitialMessage) where
  sources := [⟨"24.501", "4.4.6"⟩, ⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase containerCarriesNonCleartextCases
  demands x := x.done = true
  respected := { facts := [(hasValidContext, true), (needsNonCleartext, true), (messageIs registrationRequestName, true)], deed := containsWhole, done := true }
  broken := { facts := [(hasValidContext, true), (needsNonCleartext, true), (messageIs registrationRequestName, true)], deed := containsWhole, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerCarriesNonCleartext.watch : Watch containerCarriesNonCleartext where read := ueSteps sendsInitialMessage

def noContainerWithoutNeedCases : List StepCase :=
  [([hasValidContext, messageIs registrationRequestName], [needsNonCleartext], [omitsContainer]),
   ([hasValidContext, messageIs deregistrationRequestKind], [needsNonCleartext], [omitsContainer]),
   ([hasValidContext, messageIs serviceRequestName], [needsNonCleartext], [omitsContainer]),
   ([hasValidContext, messageIs controlPlaneRequestName], [needsNonCleartext], [omitsBothContainers])]
/-- A UE with a valid context and no non-cleartext IE to send sends the REGISTRATION REQUEST, DEREGISTRATION REQUEST or SERVICE REQUEST without NAS message container IE, and the CONTROL PLANE SERVICE REQUEST without it and without CIoT small data container IE. -/
abbrev noContainerWithoutNeed : Rule (Step sendsInitialMessage) where
  sources := [⟨"24.501", "4.4.6"⟩, ⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noContainerWithoutNeedCases
  demands x := x.done = true
  respected := { facts := [(hasValidContext, true), (messageIs registrationRequestName, true), (needsNonCleartext, false)], deed := omitsContainer, done := true }
  broken := { facts := [(hasValidContext, true), (messageIs registrationRequestName, true), (needsNonCleartext, false)], deed := omitsContainer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noContainerWithoutNeed.watch : Watch noContainerWithoutNeed where read := ueSteps sendsInitialMessage

def headerWithContainerCases : List StepCase :=
  [([withContainer], [], [setsHeader protectedHeader])]
/-- An initial NAS message with a NAS message container IE has the security header type integrity protected. -/
abbrev headerWithContainer : Rule (Step sendsInitialMessage) where
  sources := [⟨"24.501", "4.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase headerWithContainerCases
  demands x := x.done = true
  respected := { facts := [(withContainer, true)], deed := setsHeader protectedHeader, done := true }
  broken := { facts := [(withContainer, true)], deed := setsHeader protectedHeader, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerWithContainer.watch : Watch headerWithContainer where read := ueSteps sendsInitialMessage

def amfOpensContainerCases : List StepCase :=
  [([withContainer], [cameUnprotected], [deciphersValueOf messageContainer]),
   ([withContainer, messageIs registrationRequestName], [cameUnprotected], [takesInnerAsInitial]),
   ([withContainer, messageIs deregistrationRequestKind], [cameUnprotected], [takesInnerAsInitial]),
   ([withContainer, messageIs serviceRequestName], [cameUnprotected], [takesInnerAsInitial]),
   ([withSmallData, messageIs controlPlaneRequestName], [], [deciphersValueOf smallDataContainer, handlesAsIn "5.6.1.4.2"])]
/-- The AMF deciphers the value part of the NAS message container IE of an integrity protected initial NAS message; for REGISTRATION REQUEST, DEREGISTRATION REQUEST and SERVICE REQUEST it takes the message inside as the initial NAS message that triggered the procedure. It deciphers the value part of the CIoT small data container IE of a CONTROL PLANE SERVICE REQUEST and handles the message as 5.6.1.4.2 says. -/
abbrev amfOpensContainer : Rule (Step getsInitialMessage) where
  sources := [⟨"24.501", "4.4.6"⟩, ⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfOpensContainerCases
  demands x := x.done = true
  respected := { facts := [(withContainer, true), (cameUnprotected, false)], deed := deciphersValueOf messageContainer, done := true }
  broken := { facts := [(withContainer, true), (cameUnprotected, false)], deed := deciphersValueOf messageContainer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfOpensContainer.watch : Watch amfOpensContainer where read := networkSteps getsInitialMessage

def nullCipheringNewPlmnDeletesCases : List StepCase :=
  [([usesNullCiphering], [keptOverOther], [deletes fiveGContext])]
/-- A UE with 5G-EA0 selected that selects over one access a PLMN other than the registered one and its equivalents deletes its 5G NAS security context, unless the registered PLMN or an equivalent one is registering or registered over the other access. -/
abbrev nullCipheringNewPlmnDeletes : Rule (Step selectsOtherPlmn) where
  sources := [⟨"24.501", "4.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullCipheringNewPlmnDeletesCases
  demands x := x.done = true
  respected := { facts := [(usesNullCiphering, true), (keptOverOther, false)], deed := deletes fiveGContext, done := true }
  broken := { facts := [(usesNullCiphering, true), (keptOverOther, false)], deed := deletes fiveGContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullCipheringNewPlmnDeletes.watch : Watch nullCipheringNewPlmnDeletes where read := ueSteps selectsOtherPlmn

/-! ## NAS IEs -/

def homeProtectsContainersCases : List StepCase :=
  [([sorContainerIe], [], [protectedByHome]),
   ([sorOrUpuPayload], [], [protectedByHome]),
   ([entryOfSorOrUpu], [], [protectedByHome])]
/-- A SOR transparent container IE in REGISTRATION ACCEPT, a payload container IE of type SOR transparent container or UE parameters update transparent container in DL NAS TRANSPORT, and an entry of these types in multiple payloads, are integrity protected by the HPLMN or subscribed SNPN as 33.501 says. -/
abbrev homeProtectsContainers : Rule (Step networkGivesContainer) where
  sources := [⟨"24.501", "4.4.7"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase homeProtectsContainersCases
  demands x := x.done = true
  respected := { facts := [(sorContainerIe, true)], deed := protectedByHome, done := true }
  broken := { facts := [(sorContainerIe, true)], deed := protectedByHome, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeProtectsContainers.watch : Watch homeProtectsContainers where read := networkSteps networkGivesContainer

def ueMacsContainersCases : List StepCase :=
  [([sorContainerIe], [], [generatesUeMac]),
   ([sorOrUpuPayload], [], [generatesUeMac]),
   ([entryOfSorOrUpu], [], [generatesUeMac])]
/-- In a SOR transparent container IE in REGISTRATION COMPLETE, a payload container IE of these types in UL NAS TRANSPORT, or such an entry of multiple payloads, the UE generates the SoR-MAC-IUE or UPU-MAC-IUE as 33.501 says. -/
abbrev ueMacsContainers : Rule (Step ueGivesContainer) where
  sources := [⟨"24.501", "4.4.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueMacsContainersCases
  demands x := x.done = true
  respected := { facts := [(sorContainerIe, true)], deed := generatesUeMac, done := true }
  broken := { facts := [(sorContainerIe, true)], deed := generatesUeMac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMacsContainers.watch : Watch ueMacsContainers where read := ueSteps ueGivesContainer

end FiveG.Nas
