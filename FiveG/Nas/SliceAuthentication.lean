import FiveG.Nas.CommonReading
import FiveG.Nas.Abnormal

/-! The network slice-specific authentication and authorization, NSSAA (24.501 5.4.7). -/
namespace FiveG.Nas

/-! ## Its messages -/

/-- The EAP message for the S-NSSAI, and the message that takes it. -/
def relaysEapCases : List StepCase :=
  [([eapIs eapRequest, supportsNssaa, homeSlice], [], [comesToSend nssaaCommandName]),
   ([eapIs eapSuccess], [], [comesToSend nssaaResultName]),
   ([eapIs eapFailure], [], [comesToSend nssaaResultName])]

/-- For a UE that supports the procedure, and an HPLMN or SNPN S-NSSAI, the AMF sends an EAP-request message in a NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND, an EAP-success or EAP-failure message in a NETWORK SLICE-SPECIFIC AUTHENTICATION RESULT. -/
abbrev relaysEap : Rule (Step eapGiven) where
  sources := [⟨"24.501", "5.4.7.1"⟩, ⟨"24.501", "5.4.7.2.1"⟩, ⟨"24.501", "5.4.7.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase relaysEapCases
  demands x := x.done = true
  respected := { facts := [(eapIs eapRequest, true), (supportsNssaa, true), (homeSlice, true)], deed := comesToSend nssaaCommandName, done := true }
  broken := { facts := [(eapIs eapRequest, true), (supportsNssaa, true), (homeSlice, true)], deed := comesToSend nssaaCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysEap.watch : Watch relaysEap where read := commonAbout (relaysEapCases.flatMap (·.2.2)) isNetwork eapGiven

/-- When the upper layers provide an EAP-response message for the S-NSSAI, the UE sends a NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE. -/
abbrev relaysEapResponse : Rule (Step eapGiven) where
  sources := [⟨"24.501", "5.4.7.1"⟩, ⟨"24.501", "5.4.7.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (eapIs eapResponse) ∧ x.concerns [comesToSend nssaaCompleteName]
  demands x := x.done = true
  respected := { facts := [(eapIs eapResponse, true)], deed := comesToSend nssaaCompleteName, done := true }
  broken := { facts := [(eapIs eapResponse, true)], deed := comesToSend nssaaCompleteName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysEapResponse.watch : Watch relaysEapResponse where read := commonAbout [comesToSend nssaaCompleteName] isUe eapGiven

/-- The message, the outcome of the authentication, and the contents. -/
def fillsNssaaMessageCases : List StepCase :=
  [([messageIs nssaaCommandName], [], [givesEap eapRequest, givesItsSlice]),
   ([messageIs nssaaResultName], [], [givesItsSlice]),
   ([messageIs nssaaResultName, sliceAuthenticated], [], [givesEap eapSuccess]),
   ([messageIs nssaaResultName], [sliceAuthenticated], [givesEap eapFailure])]

/-- In the COMMAND, the AMF sets the EAP message IE to an EAP-request message. In the RESULT, it sets it to an EAP-success message if the authentication completed successfully, to an EAP-failure message if not. The S-NSSAI IE is the S-NSSAI to which the EAP message is related. -/
abbrev fillsNssaaMessage : Rule (Step sendsNssaa) where
  sources := [⟨"24.501", "5.4.7.1"⟩, ⟨"24.501", "5.4.7.2.1"⟩, ⟨"24.501", "5.4.7.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase fillsNssaaMessageCases
  demands x := x.done = true
  respected := { facts := [(messageIs nssaaCommandName, true)], deed := givesEap eapRequest, done := true }
  broken := { facts := [(messageIs nssaaCommandName, true)], deed := givesEap eapRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsNssaaMessage.watch : Watch fillsNssaaMessage where read := commonAbout (fillsNssaaMessageCases.flatMap (·.2.2)) isNetwork sendsNssaa

/-- In the COMPLETE, the UE sets the EAP message IE to the EAP-response message, and the S-NSSAI IE to the S-NSSAI associated with it. -/
abbrev fillsNssaaComplete : Rule (Step sendsNssaa) where
  sources := [⟨"24.501", "5.4.7.1"⟩, ⟨"24.501", "5.4.7.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (messageIs nssaaCompleteName) ∧ x.concerns [givesEap eapResponse, givesItsSlice]
  demands x := x.done = true
  respected := { facts := [(messageIs nssaaCompleteName, true)], deed := givesEap eapResponse, done := true }
  broken := { facts := [(messageIs nssaaCompleteName, true)], deed := givesEap eapResponse, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsNssaaComplete.watch : Watch fillsNssaaComplete where read := commonAbout [givesEap eapResponse, givesItsSlice] isUe sendsNssaa

/-- The network can invoke the procedure for a UE that supports it, and for an HPLMN S-NSSAI or an SNPN S-NSSAI. -/
abbrev mayAuthenticateSlice : Rule (Step sendsNssaa) where
  sources := [⟨"24.501", "5.4.7.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is (messageIs nssaaCommandName) ∧ x.is supportsNssaa ∧ x.is homeSlice ∧ x.concerns [givesEap eapRequest]
  demands x := x.done = true
  respected := { facts := [(messageIs nssaaCommandName, true), (supportsNssaa, true), (homeSlice, true)], deed := givesEap eapRequest, done := true }
  broken := { facts := [(messageIs nssaaCommandName, true), (supportsNssaa, true), (homeSlice, true)], deed := givesEap eapRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAuthenticateSlice.watch : Watch mayAuthenticateSlice where read := commonAbout [givesEap eapRequest] isNetwork sendsNssaa

/-- The UE does not support the procedure; the S-NSSAI is another one. -/
def authenticatesNoOtherCases : List StepCase :=
  [([eapIs eapRequest], [supportsNssaa], [comesToSend nssaaCommandName]),
   ([eapIs eapRequest], [homeSlice], [comesToSend nssaaCommandName])]

/-- It does not invoke it for a UE that does not support it, nor for another S-NSSAI. -/
abbrev authenticatesNoOther : Rule (Step eapGiven) where
  sources := [⟨"24.501", "5.4.7.1"⟩, ⟨"24.501", "5.4.7.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase authenticatesNoOtherCases
  demands x := x.done = false
  respected := { facts := [(eapIs eapRequest, true), (supportsNssaa, false)], deed := comesToSend nssaaCommandName, done := false }
  broken := { facts := [(eapIs eapRequest, true), (supportsNssaa, false)], deed := comesToSend nssaaCommandName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticatesNoOther.watch : Watch authenticatesNoOther where read := commonAbout (authenticatesNoOtherCases.flatMap (·.2.2)) isNetwork eapGiven

/-- The AMF sets the authenticator retransmission timer of EAP to infinite. -/
abbrev setsAuthenticatorTimer : Rule (Step sendsNssaa) where
  sources := [⟨"24.501", "5.4.7.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (messageIs nssaaCommandName) ∧ x.concerns [setsInfiniteTimer]
  demands x := x.done = true
  respected := { facts := [(messageIs nssaaCommandName, true)], deed := setsInfiniteTimer, done := true }
  broken := { facts := [(messageIs nssaaCommandName, true)], deed := setsInfiniteTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsAuthenticatorTimer.watch : Watch setsAuthenticatorTimer where read := commonAbout [setsInfiniteTimer] isNetwork sendsNssaa

/-- With the NETWORK SLICE-SPECIFIC AUTHENTICATION RESULT, the AMF retains the authentication result for the UE and the S-NSSAI. -/
abbrev retainsOutcome : Rule (Step sendsNssaa) where
  sources := [⟨"24.501", "5.4.7.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (messageIs nssaaResultName) ∧ x.concerns [retains nssaaOutcome]
  demands x := x.done = true
  respected := { facts := [(messageIs nssaaResultName, true)], deed := retains nssaaOutcome, done := true }
  broken := { facts := [(messageIs nssaaResultName, true)], deed := retains nssaaOutcome, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retainsOutcome.watch : Watch retainsOutcome where read := commonAbout [retains nssaaOutcome] isNetwork sendsNssaa

/-- The UE is registered to the PLMN over one access at least. -/
abbrev Step.registeredSomewhere {c : Act} {p : Part} (x : Step c p) : Prop := ∃ a ∈ Access.all, x.is (registered a)

/-- It does not delete this result while the UE is registered to the PLMN. -/
abbrev keepsOutcome : Rule (Step anyTime) where
  sources := [⟨"24.501", "5.4.7.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.registeredSomewhere ∧ x.concerns [deletes nssaaOutcome]
  demands x := x.done = false
  respected := { facts := [(registered .gpp, true)], deed := deletes nssaaOutcome, done := false }
  broken := { facts := [(registered .gpp, true)], deed := deletes nssaaOutcome, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsOutcome.watch : Watch keepsOutcome where read := commonAbout [deletes nssaaOutcome] isNetwork anyTime

/-! ## What the receiver does -/

/-- The message received; the COMMAND is not one that the UE has to ignore. -/
def passesEapUpCases : List StepCase :=
  [([messageIs nssaaCommandName], [commandIgnored], [tellsUpper eapAndSlice]),
   ([messageIs nssaaResultName], [], [tellsUpper eapAndSlice])]

/-- Upon receipt of a COMMAND or a RESULT, the UE passes the EAP message and the S-NSSAI to the upper layers. -/
abbrev passesEapUp : Rule (Step getsNssaa) where
  sources := [⟨"24.501", "5.4.7.2.1"⟩, ⟨"24.501", "5.4.7.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesEapUpCases
  demands x := x.done = true
  respected := { facts := [(messageIs nssaaCommandName, true), (commandIgnored, false)], deed := tellsUpper eapAndSlice, done := true }
  broken := { facts := [(messageIs nssaaCommandName, true), (commandIgnored, false)], deed := tellsUpper eapAndSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesEapUp.watch : Watch passesEapUp where read := commonAbout (passesEapUpCases.flatMap (·.2.2)) isUe getsNssaa

/-- Upon receipt of a COMPLETE, the AMF passes the EAP-response message with the S-NSSAI to the upper layers, or provides them to the AAA-S via the NSSAAF. -/
abbrev passesResponseOn : Rule (Step getsNssaa) where
  sources := [⟨"24.501", "5.4.7.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (messageIs nssaaCompleteName) ∧ x.concerns [passesEapOn]
  demands x := x.done = true
  respected := { facts := [(messageIs nssaaCompleteName, true)], deed := passesEapOn, done := true }
  broken := { facts := [(messageIs nssaaCompleteName, true)], deed := passesEapOn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesResponseOn.watch : Watch passesResponseOn where read := commonAbout [passesEapOn] isNetwork getsNssaa

/-- Apart from this, from T3346 and from the COMPLETE that it sends, the NSSAA is transparent to the 5GMM layer of the UE. -/
abbrev nssaaIsTransparent : Rule (Step getsNssaa) where
  sources := [⟨"24.501", "5.4.7.2.1"⟩, ⟨"24.501", "5.4.7.2.2"⟩, ⟨"24.501", "5.4.7.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [actsBeside]
  demands x := x.done = false
  respected := { facts := [], deed := actsBeside, done := false }
  broken := { facts := [], deed := actsBeside, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaaIsTransparent.watch : Watch nssaaIsTransparent where read := commonAbout [actsBeside] isUe getsNssaa

/-! ## Collisions in the UE -/

/-- The request that the UE has sent, and its procedure. -/
def ignoresNssaaCommandCases : List StepCase :=
  [([isNssaaCommand, underWay, over .gpp, ownFor .gpp], [isConfigurationUpdate, isServiceLevelAa], [ignores theMessage, continues ueDeregistration]),
   ([isNssaaCommand, underWay, over .non, ownFor .non], [isConfigurationUpdate, isServiceLevelAa], [ignores theMessage, continues ueDeregistration]),
   ([isNssaaCommand, during aService, wantsRelease], [underWay, isConfigurationUpdate, isServiceLevelAa], [ignores theMessage, continues serviceProcedure]),
   ([isNssaaCommand, during anUpdate, givesUnavailability], [givesItsStart, underWay, isConfigurationUpdate, isServiceLevelAa], [ignores theMessage, continues registrationProcedure])]

/-- The UE ignores a NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND and proceeds with its own procedure if it has sent a DEREGISTRATION REQUEST for the access of this message, if its service request has the request type "NAS signalling connection release", or if its registration update has the Unavailability information IE without the start of the unavailability period. -/
abbrev ignoresNssaaCommand : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.4.7.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresNssaaCommandCases
  demands x := x.done = true
  respected := { facts := [(isNssaaCommand, true), (underWay, true), (over .gpp, true), (ownFor .gpp, true), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := true }
  broken := { facts := [(isNssaaCommand, true), (underWay, true), (over .gpp, true), (ownFor .gpp, true), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresNssaaCommand.watch : Watch ignoresNssaaCommand where read := commonAbout (ignoresNssaaCommandCases.flatMap (·.2.2)) isUe getsCommon

/-- The request that the UE has sent, and its procedure. -/
def proceedsWithNssaaCases : List StepCase :=
  [([isNssaaCommand, underWay, over .gpp], [over .non, ownFor .gpp, isConfigurationUpdate, isServiceLevelAa], [continues commonProcedure, continues ueDeregistration]),
   ([isNssaaCommand, underWay, over .non], [over .gpp, ownFor .non, isConfigurationUpdate, isServiceLevelAa], [continues commonProcedure, continues ueDeregistration]),
   ([isNssaaCommand, during aService], [wantsRelease, underWay, during anUpdate, isConfigurationUpdate, isServiceLevelAa], [continues commonProcedure, continues serviceProcedure]),
   ([isNssaaCommand, during anUpdate], [givesUnavailability, underWay, during aService, isConfigurationUpdate, isServiceLevelAa], [continues commonProcedure, continues registrationProcedure]),
   ([isNssaaCommand, during anUpdate, givesUnavailability, givesItsStart], [underWay, during aService, isConfigurationUpdate, isServiceLevelAa], [continues commonProcedure, continues registrationProcedure])]

/-- With a DEREGISTRATION REQUEST for the other access, a service request without this request type, a registration update without the Unavailability information IE or with the start of the unavailability period, the UE proceeds with both procedures. -/
abbrev proceedsWithNssaa : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.4.7.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase proceedsWithNssaaCases
  demands x := x.done = true
  respected := { facts := [(isNssaaCommand, true), (underWay, true), (over .gpp, true), (over .non, false), (ownFor .gpp, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := continues commonProcedure, done := true }
  broken := { facts := [(isNssaaCommand, true), (underWay, true), (over .gpp, true), (over .non, false), (ownFor .gpp, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := continues commonProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proceedsWithNssaa.watch : Watch proceedsWithNssaa where read := commonAbout (proceedsWithNssaaCases.flatMap (·.2.2)) isUe getsCommon

/-- The same cases, for what the UE then does not do. -/
def doesNotIgnoreNssaaCases : List StepCase :=
  [([isNssaaCommand, underWay, over .gpp], [over .non, ownFor .gpp, isConfigurationUpdate, isServiceLevelAa], [ignores theMessage]),
   ([isNssaaCommand, underWay, over .non], [over .gpp, ownFor .non, isConfigurationUpdate, isServiceLevelAa], [ignores theMessage]),
   ([isNssaaCommand, during aService], [wantsRelease, underWay, during anUpdate, isConfigurationUpdate, isServiceLevelAa], [ignores theMessage]),
   ([isNssaaCommand, during anUpdate], [givesUnavailability, underWay, during aService, isConfigurationUpdate, isServiceLevelAa], [ignores theMessage]),
   ([isNssaaCommand, during anUpdate, givesUnavailability, givesItsStart], [underWay, during aService, isConfigurationUpdate, isServiceLevelAa], [ignores theMessage])]

/-- In these cases, the UE does not ignore the NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND. -/
abbrev doesNotIgnoreNssaa : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.4.7.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase doesNotIgnoreNssaaCases
  demands x := x.done = false
  respected := { facts := [(isNssaaCommand, true), (underWay, true), (over .gpp, true), (over .non, false), (ownFor .gpp, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := false }
  broken := { facts := [(isNssaaCommand, true), (underWay, true), (over .gpp, true), (over .non, false), (ownFor .gpp, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotIgnoreNssaa.watch : Watch doesNotIgnoreNssaa where read := commonAbout (doesNotIgnoreNssaaCases.flatMap (·.2.2)) isUe getsCommon

end FiveG.Nas
