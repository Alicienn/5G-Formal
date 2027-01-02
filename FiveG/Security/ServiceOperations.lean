import FiveG.Security.Events

/-! The services of security of the AUSF, the UDM, the NRF and the NSSAAF as far as no message that is read here shows them: which services each one offers, and the inputs and outputs of the operations of the NSSAAF and of two of the UDM (33.501 14).
The messages of the other operations are in `SecurityServices.lean`. The operations for ProSe and for GBA are in 33.503 and 33.220. That the AMF is subscribed without asking is a note. Most operations of 14.4 have no optional input and output, and no rule then. -/
namespace FiveG.Security

/-! ## The services that are offered (33.501 14.1 to 14.4) -/

def securityServicesAreOfferedCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["offers Nausf_UEAuthentication", "offers Nausf_SoRProtection_Protect", "offers Nausf_UPUProtection_Protect"] },
   { who := ["UDM"], deeds := ["offers Nudm_UEAuthentication_Get", "offers Nudm_UEAuthentication_ResultConfirmation", "offers Nudm_UEAuthentication_GetProseAv", "offers Nudm_UEAuthentication_GetGbaAv", "offers Nudm_UECM_AuthTrigger", "offers Nudm_UECM_Re-AuthenticationNotification"] },
   { who := ["NRF"], deeds := ["offers Nnrf_AccessToken_Get", "offers Nnrf_AccessToken_RetrieveKey"] },
   { who := ["NSSAAF"], deeds := ["offers Nnssaaf_NSSAA_Authenticate", "offers Nnssaaf_NSSAA_Re-AuthenticationNotification", "offers Nnssaaf_NSSAA_RevocationNotification", "offers Nnssaaf_AIW_Authenticate"] }]

/-- The AUSF authenticates UEs and protects the steering of roaming and the update of UE parameters; the UDM gives authentication data, takes results and has two operations that start a new authentication; the NRF gives tokens and the keys that validate them; the NSSAAF authenticates for slices, and for holders of credentials with a AAA server. -/
abbrev securityServicesAreOffered : Rule (SecurityStep "offers its services of security") where
  sources := [⟨"33.501", "14.1.1"⟩, ⟨"33.501", "14.1.3"⟩, ⟨"33.501", "14.1.4"⟩, ⟨"33.501", "14.2.1"⟩, ⟨"33.501", "14.3.1"⟩, ⟨"33.501", "14.4.1.1"⟩, ⟨"33.501", "14.4.2.1"⟩]
  strength := .must
  actors := ["AUSF", "UDM", "NRF", "NSSAAF"]
  applies x := x.inCase securityServicesAreOfferedCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "offers Nausf_UEAuthentication", done := true }
  broken := { roles := ["AUSF"], deed := "offers Nausf_UEAuthentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityServicesAreOffered.watch : Watch securityServicesAreOffered where read := onOccasion "offers its services of security" securityServicesAreOfferedCases

def akaServicesResynchronizeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["uses Nausf_UEAuthentication_Authenticate to recover"] },
   { who := ["AUSF"], deeds := ["uses Nudm_UEAuthentication_Get to recover"] }]

/-- The operation that starts an authentication, and the one that gets its data, also serve after a synchronisation failure. -/
abbrev akaServicesResynchronize : Rule (SecurityStep "recovers from a synchronisation failure of an AKA based authentication") where
  sources := [⟨"33.501", "14.1.1"⟩, ⟨"33.501", "14.2.2"⟩]
  strength := .may
  actors := ["AMF", "AUSF"]
  applies x := x.inCase akaServicesResynchronizeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "uses Nausf_UEAuthentication_Authenticate to recover", done := true }
  broken := { roles := ["AMF"], deed := "uses Nausf_UEAuthentication_Authenticate to recover", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def akaServicesResynchronize.watch : Watch akaServicesResynchronize where read := onOccasion "recovers from a synchronisation failure of an AKA based authentication" akaServicesResynchronizeCases

def staleParametersAreDeletedCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["deletes KAUSF", "deletes the SoR counter", "deletes the UE parameter update counter"] }]

/-- The AUSF deletes KAUSF and both counters, that of the steering and that of the parameters update. -/
abbrev staleParametersAreDeleted : Rule (SecurityStep "receives Nausf_UEAuthentication_deregister for a SUPI") where
  sources := [⟨"33.501", "14.1.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase staleParametersAreDeletedCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "deletes KAUSF", done := true }
  broken := { roles := ["AUSF"], deed := "deletes KAUSF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staleParametersAreDeleted.watch : Watch staleParametersAreDeleted where read := onOccasion "receives Nausf_UEAuthentication_deregister for a SUPI" staleParametersAreDeletedCases

def udmAsksForTheDeletionCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the authentication was successful"], deeds := ["requests the old AUSF to clear the stale security parameters with Nausf_UEAuthentication_deregister"] }]

/-- The UDM asks the AUSF of before for this by the deregister operation, after the UE was authenticated with success in another instance. -/
abbrev udmAsksForTheDeletion : Rule (SecurityStep "has a UE authenticated in another AUSF instance") where
  sources := [⟨"33.501", "14.1.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmAsksForTheDeletionCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the authentication was successful", true)], deed := "requests the old AUSF to clear the stale security parameters with Nausf_UEAuthentication_deregister", done := true }
  broken := { roles := ["UDM"], facts := [("the authentication was successful", true)], deed := "requests the old AUSF to clear the stale security parameters with Nausf_UEAuthentication_deregister", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmAsksForTheDeletion.watch : Watch udmAsksForTheDeletion where read := onOccasion "has a UE authenticated in another AUSF instance" udmAsksForTheDeletionCases

def wrappedCounterIsAnErrorCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["returns the error counter_wrap"] }]

/-- In the place of the code and the counter there is then the error counter_wrap. -/
abbrev wrappedCounterIsAnError : Rule (SecurityStep "cannot protect SoR or UPU information because the counter would wrap") where
  sources := [⟨"33.501", "14.1.3"⟩, ⟨"33.501", "14.1.4"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase wrappedCounterIsAnErrorCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "returns the error counter_wrap", done := true }
  broken := { roles := ["AUSF"], deed := "returns the error counter_wrap", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrappedCounterIsAnError.watch : Watch wrappedCounterIsAnError where read := onOccasion "cannot protect SoR or UPU information because the counter would wrap" wrappedCounterIsAnErrorCases

def akmaDataMayBeGivenCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the subscriber has an AKMA subscription"], deeds := ["includes the AKMA Indication and the Routing indicator"] }]

/-- The UDM may give the AKMA indication and the routing indicator for a subscriber with an AKMA subscription. -/
abbrev akmaDataMayBeGiven : Rule (SecurityStep "answers Nudm_UEAuthentication_Get") where
  sources := [⟨"33.501", "14.2.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase akmaDataMayBeGivenCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the subscriber has an AKMA subscription", true)], deed := "includes the AKMA Indication and the Routing indicator", done := true }
  broken := { roles := ["UDM"], facts := [("the subscriber has an AKMA subscription", true)], deed := "includes the AKMA Indication and the Routing indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def akmaDataMayBeGiven.watch : Watch akmaDataMayBeGiven where read := onOccasion "answers Nudm_UEAuthentication_Get" akmaDataMayBeGivenCases

def akmaDataNeedTheSubscriptionCases : List SecurityCase :=
  [{ who := ["UDM"], no := ["the subscriber has an AKMA subscription"], deeds := ["includes the AKMA Indication and the Routing indicator"] }]

/-- Without such a subscription it gives neither. -/
abbrev akmaDataNeedTheSubscription : Rule (SecurityStep "answers Nudm_UEAuthentication_Get") where
  sources := [⟨"33.501", "14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase akmaDataNeedTheSubscriptionCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the subscriber has an AKMA subscription", false)], deed := "includes the AKMA Indication and the Routing indicator", done := false }
  broken := { roles := ["UDM"], facts := [("the subscriber has an AKMA subscription", false)], deed := "includes the AKMA Indication and the Routing indicator", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def akmaDataNeedTheSubscription.watch : Watch akmaDataNeedTheSubscription where read := onOccasion "answers Nudm_UEAuthentication_Get" akmaDataNeedTheSubscriptionCases

/-! ## A new authentication asked through the UDM (33.501 14.2.6, 14.2.7) -/

def nfNamesTheUeToTheUdmCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["includes the SUPI"] }]

/-- The request of the NF has the SUPI. -/
abbrev nfNamesTheUeToTheUdm : Rule (SecurityStep "requests the UDM to trigger a primary authentication with Nudm_UECM_AuthTrigger") where
  sources := [⟨"33.501", "14.2.6"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase nfNamesTheUeToTheUdmCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "includes the SUPI", done := true }
  broken := { roles := ["NF"], deed := "includes the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfNamesTheUeToTheUdm.watch : Watch nfNamesTheUeToTheUdm where read := onOccasion "requests the UDM to trigger a primary authentication with Nudm_UECM_AuthTrigger" nfNamesTheUeToTheUdmCases

def udmNamesTheUeToTheAmfCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["includes the SUPI"] }]

/-- So has the request of the UDM to the AMF. -/
abbrev udmNamesTheUeToTheAmf : Rule (SecurityStep "requests the AMF to authenticate a UE with Nudm_UECM_Re-AuthenticationNotification") where
  sources := [⟨"33.501", "14.2.7"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmNamesTheUeToTheAmfCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "includes the SUPI", done := true }
  broken := { roles := ["UDM"], deed := "includes the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmNamesTheUeToTheAmf.watch : Watch udmNamesTheUeToTheAmf where read := onOccasion "requests the AMF to authenticate a UE with Nudm_UECM_Re-AuthenticationNotification" udmNamesTheUeToTheAmfCases

def amfTellsTheOutcomeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["returns Success or a Failure cause"] }]

/-- The AMF answers with success, or with the cause of a failure. -/
abbrev amfTellsTheOutcome : Rule (SecurityStep "receives Nudm_UECM_Re-AuthenticationNotification") where
  sources := [⟨"33.501", "14.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfTellsTheOutcomeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "returns Success or a Failure cause", done := true }
  broken := { roles := ["AMF"], deed := "returns Success or a Failure cause", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfTellsTheOutcome.watch : Watch amfTellsTheOutcome where read := onOccasion "receives Nudm_UECM_Re-AuthenticationNotification" amfTellsTheOutcomeCases

/-! ## The operations of the NSSAAF (33.501 14.4) -/

def nssaafRequestHasItsInputsCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["includes the GPSI", "includes the S-NSSAI"] },
   { who := ["AMF"], so := ["it is the initial NSSAA request"], deeds := ["includes the EAP ID Response"] },
   { who := ["AMF"], no := ["it is the initial NSSAA request"], deeds := ["includes an EAP message"] }]

/-- The first request has the EAP ID response and the later ones an EAP message; all have the GPSI and the S-NSSAI. -/
abbrev nssaafRequestHasItsInputs : Rule (SecurityStep "sends Nnssaaf_NSSAA_Authenticate for a UE") where
  sources := [⟨"33.501", "14.4.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nssaafRequestHasItsInputsCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "includes the GPSI", done := true }
  broken := { roles := ["AMF"], deed := "includes the GPSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafRequestHasItsInputs.watch : Watch nssaafRequestHasItsInputs where read := onOccasion "sends Nnssaaf_NSSAA_Authenticate for a UE" nssaafRequestHasItsInputsCases

def nssaafRelaysToTheServerCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["relays the EAP message towards the AAA-S of the requested S-NSSAI"] }]

/-- The NSSAAF relays the message to the AAA-S that serves the S-NSSAI asked for. -/
abbrev nssaafRelaysToTheServer : Rule (SecurityStep "receives Nnssaaf_NSSAA_Authenticate") where
  sources := [⟨"33.501", "14.4.1.2"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafRelaysToTheServerCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "relays the EAP message towards the AAA-S of the requested S-NSSAI", done := true }
  broken := { roles := ["NSSAAF"], deed := "relays the EAP message towards the AAA-S of the requested S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafRelaysToTheServer.watch : Watch nssaafRelaysToTheServer where read := onOccasion "receives Nnssaaf_NSSAA_Authenticate" nssaafRelaysToTheServerCases

def nssaafAnswerHasItsOutputsCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["includes an EAP message", "includes the GPSI", "includes the S-NSSAI"] }]

/-- Its answer has an EAP message, the GPSI and the S-NSSAI. -/
abbrev nssaafAnswerHasItsOutputs : Rule (SecurityStep "answers Nnssaaf_NSSAA_Authenticate") where
  sources := [⟨"33.501", "14.4.1.2"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafAnswerHasItsOutputsCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "includes an EAP message", done := true }
  broken := { roles := ["NSSAAF"], deed := "includes an EAP message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafAnswerHasItsOutputs.watch : Watch nssaafAnswerHasItsOutputs where read := onOccasion "answers Nnssaaf_NSSAA_Authenticate" nssaafAnswerHasItsOutputsCases

def nssaafNotificationHasItsInputsCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["includes the GPSI", "includes the S-NSSAI"] }]

/-- Both notifications name the UE by the GPSI and the slice by the S-NSSAI. -/
abbrev nssaafNotificationHasItsInputs : Rule (SecurityStep "sends a notification of the Nnssaaf_NSSAA service") where
  sources := [⟨"33.501", "14.4.1.3"⟩, ⟨"33.501", "14.4.1.4"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafNotificationHasItsInputsCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "includes the GPSI", done := true }
  broken := { roles := ["NSSAAF"], deed := "includes the GPSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafNotificationHasItsInputs.watch : Watch nssaafNotificationHasItsInputs where read := onOccasion "sends a notification of the Nnssaaf_NSSAA service" nssaafNotificationHasItsInputsCases

def aiwRequestHasItsInputsCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["it is EAP authentication", "it is the initial authentication request"], deeds := ["includes the SUPI"] },
   { who := ["AUSF"], so := ["it is EAP authentication"], no := ["it is the initial authentication request"], deeds := ["includes the EAP message"] },
   { who := ["AUSF"], so := ["it is for the inner method of EAP-TTLS"], deeds := ["includes the inner method container"] }]

/-- With EAP, the first request has the SUPI and the later ones an EAP message. With EAP-TTLS, where an inner method goes this way, there is the container of this method. -/
abbrev aiwRequestHasItsInputs : Rule (SecurityStep "sends Nnssaaf_AIW_Authenticate for a UE") where
  sources := [⟨"33.501", "14.4.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase aiwRequestHasItsInputsCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("it is EAP authentication", true), ("it is the initial authentication request", true)], deed := "includes the SUPI", done := true }
  broken := { roles := ["AUSF"], facts := [("it is EAP authentication", true), ("it is the initial authentication request", true)], deed := "includes the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiwRequestHasItsInputs.watch : Watch aiwRequestHasItsInputs where read := onOccasion "sends Nnssaaf_AIW_Authenticate for a UE" aiwRequestHasItsInputsCases

def nssaafRelaysForTheHolderCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["relays the EAP or inner method message towards the AAA Server"] },
   { who := ["NSSAAF"], so := ["a protocol conversion is needed"], deeds := ["performs the protocol conversion"] }]

/-- The NSSAAF relays the message to the AAA server and converts the protocol where needed. -/
abbrev nssaafRelaysForTheHolder : Rule (SecurityStep "receives Nnssaaf_AIW_Authenticate") where
  sources := [⟨"33.501", "14.4.2.2"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafRelaysForTheHolderCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "relays the EAP or inner method message towards the AAA Server", done := true }
  broken := { roles := ["NSSAAF"], deed := "relays the EAP or inner method message towards the AAA Server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafRelaysForTheHolder.watch : Watch nssaafRelaysForTheHolder where read := onOccasion "receives Nnssaaf_AIW_Authenticate" nssaafRelaysForTheHolderCases

def aiwAnswerHasItsOutputsCases : List SecurityCase :=
  [{ who := ["NSSAAF"], so := ["it is EAP authentication"], deeds := ["includes the EAP message", "includes the authentication result"] },
   { who := ["NSSAAF"], so := ["it is EAP authentication", "the authentication succeeded"], deeds := ["includes the MSK", "includes the SUPI"] },
   { who := ["NSSAAF"], so := ["it is for the inner method of EAP-TTLS"], deeds := ["includes the inner method container"] }]

/-- With EAP, the answer has an EAP message and the result; after a success, the MSK and the SUPI too. For an inner method of EAP-TTLS it has the container. -/
abbrev aiwAnswerHasItsOutputs : Rule (SecurityStep "answers Nnssaaf_AIW_Authenticate") where
  sources := [⟨"33.501", "14.4.2.2"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase aiwAnswerHasItsOutputsCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], facts := [("it is EAP authentication", true)], deed := "includes the EAP message", done := true }
  broken := { roles := ["NSSAAF"], facts := [("it is EAP authentication", true)], deed := "includes the EAP message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiwAnswerHasItsOutputs.watch : Watch aiwAnswerHasItsOutputs where read := onOccasion "answers Nnssaaf_AIW_Authenticate" aiwAnswerHasItsOutputsCases

end FiveG.Security
