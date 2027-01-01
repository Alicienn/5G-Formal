import FiveG.Security.Events

/-! What the home network does with the result of an authentication (33.501 6.1.4), and how it asks for a new one (6.1.5).
6.1.4.2 gives advice to operators and asks for nothing. The home network triggered authentication is an option of each network: its rules suppose that both networks support it.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## the result of an authentication in the home network (33.501 6.1.4) -/

def resultIsConfirmedToTheUdmCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["sends the UDM the result with Nudm_UEAuthentication_ResultConfirmation", "gives the SUPI", "gives the time of the authentication", "gives the type of the authentication", "gives the serving network name"] }]

/-- The AUSF tells the UDM the result and the time of an authentication with Nudm_UEAuthentication_ResultConfirmation: with the SUPI, the time, the type of the authentication (an EAP method, or 5G AKA) and the serving network name. The note of the clause lets an operator be content with successes, where the shall covers failures too. -/
abbrev resultIsConfirmedToTheUdm : Rule (SecurityStep "has the result of an authentication") where
  sources := [⟨"33.501", "6.1.4.1a"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase resultIsConfirmedToTheUdmCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "sends the UDM the result with Nudm_UEAuthentication_ResultConfirmation", done := true }
  broken := { roles := ["AUSF"], deed := "sends the UDM the result with Nudm_UEAuthentication_ResultConfirmation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resultIsConfirmedToTheUdm.watch : Watch resultIsConfirmedToTheUdm where read := onOccasion "has the result of an authentication" resultIsConfirmedToTheUdmCases

def udmStoresTheStatusCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["stores the SUPI, the result, the time and the serving network name", "answers the AUSF"] }]

/-- The UDM stores the SUPI, the result, the time and the serving network name, and answers the AUSF. -/
abbrev udmStoresTheStatus : Rule (SecurityStep "is told the result of an authentication by the AUSF") where
  sources := [⟨"33.501", "6.1.4.1a"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmStoresTheStatusCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "stores the SUPI, the result, the time and the serving network name", done := true }
  broken := { roles := ["UDM"], deed := "stores the SUPI, the result, the time and the serving network name", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmStoresTheStatus.watch : Watch udmStoresTheStatus where read := onOccasion "is told the result of an authentication by the AUSF" udmStoresTheStatusCases

def udmStoresTheAusfCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the authentication succeeded"], deeds := ["stores the AUSF instance that reported it"] }]

/-- After a success, the UDM stores which AUSF instance reported it: this one has the latest KAUSF. -/
abbrev udmStoresTheAusf : Rule (SecurityStep "is told the result of an authentication by the AUSF") where
  sources := [⟨"33.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmStoresTheAusfCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the authentication succeeded", true)], deed := "stores the AUSF instance that reported it", done := true }
  broken := { roles := ["UDM"], facts := [("the authentication succeeded", true)], deed := "stores the AUSF instance that reported it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmStoresTheAusf.watch : Watch udmStoresTheAusf where read := onOccasion "is told the result of an authentication by the AUSF" udmStoresTheAusfCases

def udmMayClearTheOldAusfCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the authentication succeeded", "another AUSF instance had authenticated the UE before"], deeds := ["asks the old AUSF to clear the stale security parameters"] }]

/-- If another AUSF instance had authenticated the UE before, the UDM may ask it to clear what is stale: KAUSF, the SOR counter and the UE parameter update counter. -/
abbrev udmMayClearTheOldAusf : Rule (SecurityStep "is told the result of an authentication by the AUSF") where
  sources := [⟨"33.501", "6.1.4.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayClearTheOldAusfCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the authentication succeeded", true), ("another AUSF instance had authenticated the UE before", true)], deed := "asks the old AUSF to clear the stale security parameters", done := true }
  broken := { roles := ["UDM"], facts := [("the authentication succeeded", true), ("another AUSF instance had authenticated the UE before", true)], deed := "asks the old AUSF to clear the stale security parameters", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayClearTheOldAusf.watch : Watch udmMayClearTheOldAusf where read := onOccasion "is told the result of an authentication by the AUSF" udmMayClearTheOldAusfCases

def udmClearsNoOtherCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the authentication succeeded"], no := ["another AUSF instance had authenticated the UE before"], deeds := ["asks the old AUSF to clear the stale security parameters"] }]

/-- Without another AUSF instance before, there is nothing stale to clear. -/
abbrev udmClearsNoOther : Rule (SecurityStep "is told the result of an authentication by the AUSF") where
  sources := [⟨"33.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmClearsNoOtherCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the authentication succeeded", true), ("another AUSF instance had authenticated the UE before", false)], deed := "asks the old AUSF to clear the stale security parameters", done := false }
  broken := { roles := ["UDM"], facts := [("the authentication succeeded", true), ("another AUSF instance had authenticated the UE before", false)], deed := "asks the old AUSF to clear the stale security parameters", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmClearsNoOther.watch : Watch udmClearsNoOther where read := onOccasion "is told the result of an authentication by the AUSF" udmClearsNoOtherCases

def clearingUsesDeregisterCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["uses Nausf_UEAuthentication_deregister"] }]

/-- For this the UDM uses the Nausf_UEAuthentication_deregister operation. -/
abbrev clearingUsesDeregister : Rule (SecurityStep "decides to delete the security parameters in the old AUSF") where
  sources := [⟨"33.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase clearingUsesDeregisterCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "uses Nausf_UEAuthentication_deregister", done := true }
  broken := { roles := ["UDM"], deed := "uses Nausf_UEAuthentication_deregister", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clearingUsesDeregister.watch : Watch clearingUsesDeregister where read := onOccasion "decides to delete the security parameters in the old AUSF" clearingUsesDeregisterCases

def laterProceduresAreLinkedCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["links the procedure to the reported authentication"] }]

/-- What the AUSF reported serves to link the authentication to the procedures that follow. -/
abbrev laterProceduresAreLinked : Rule (SecurityStep "receives a later procedure for the UE") where
  sources := [⟨"33.501", "6.1.4.1a"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase laterProceduresAreLinkedCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "links the procedure to the reported authentication", done := true }
  broken := { roles := ["UDM"], deed := "links the procedure to the reported authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterProceduresAreLinked.watch : Watch laterProceduresAreLinked where read := onOccasion "receives a later procedure for the UE" laterProceduresAreLinkedCases

def udmMayActAgainstFraudCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["applies the policy of the home operator against fraud"] }]

/-- When a procedure for the UE comes later, such as a registration of its AMF, the UDM may act against fraud as the home operator has it. -/
abbrev udmMayActAgainstFraud : Rule (SecurityStep "receives a later procedure for the UE") where
  sources := [⟨"33.501", "6.1.4.1a"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayActAgainstFraudCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "applies the policy of the home operator against fraud", done := true }
  broken := { roles := ["UDM"], deed := "applies the policy of the home operator against fraud", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayActAgainstFraud.watch : Watch udmMayActAgainstFraud where read := onOccasion "receives a later procedure for the UE" udmMayActAgainstFraudCases

/-! ## authentication that the home network triggers (33.501 6.1.5) -/

def homeTriggerIsOptionalCases : List SecurityCase :=
  [{ who := ["UDM", "AMF"], deeds := ["supports home network triggered authentication"] }]

/-- Each of the two networks may support the authentication that the home network triggers. -/
abbrev homeTriggerIsOptional : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "6.1.5.1"⟩]
  strength := .may
  actors := ["UDM", "AMF"]
  applies x := x.inCase homeTriggerIsOptionalCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "supports home network triggered authentication", done := true }
  broken := { roles := ["UDM"], deed := "supports home network triggered authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeTriggerIsOptional.watch : Watch homeTriggerIsOptional where read := onOccasion "declares what it supports" homeTriggerIsOptionalCases

def amfGivesACallbackCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["both networks support home network triggered authentication"], deeds := ["gives a callback URI for re-authentication"] }]

/-- The AMF gives a callback URI when it registers the UE in the UDM, where it can later be told to authenticate the UE again. -/
abbrev amfGivesACallback : Rule (SecurityStep "registers a UE in the UDM") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfGivesACallbackCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("both networks support home network triggered authentication", true)], deed := "gives a callback URI for re-authentication", done := true }
  broken := { roles := ["AMF"], facts := [("both networks support home network triggered authentication", true)], deed := "gives a callback URI for re-authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfGivesACallback.watch : Watch amfGivesACallback where read := onOccasion "registers a UE in the UDM" amfGivesACallbackCases

def udmMayTriggerCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["both networks support home network triggered authentication"], no := ["a primary authentication of the UE is ongoing"], deeds := ["triggers a primary authentication"] }]

/-- The UDM may trigger an authentication of its own accord, as its policy says: for a procedure of the UE or towards it, or for an event of another NF. -/
abbrev udmMayTrigger : Rule (SecurityStep "has an event that can call for an authentication") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayTriggerCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("a primary authentication of the UE is ongoing", false)], deed := "triggers a primary authentication", done := true }
  broken := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("a primary authentication of the UE is ongoing", false)], deed := "triggers a primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayTrigger.watch : Watch udmMayTrigger where read := onOccasion "has an event that can call for an authentication" udmMayTriggerCases

def udmDoesNotTriggerTwiceCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["both networks support home network triggered authentication", "a primary authentication of the UE is ongoing"], deeds := ["triggers a primary authentication"] }]

/-- The UDM triggers none while a primary authentication of the UE is under way. Only a sentence of NOTE A and of the paragraph that it runs into says so. -/
abbrev udmDoesNotTriggerTwice : Rule (SecurityStep "has an event that can call for an authentication") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmDoesNotTriggerTwiceCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("a primary authentication of the UE is ongoing", true)], deed := "triggers a primary authentication", done := false }
  broken := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("a primary authentication of the UE is ongoing", true)], deed := "triggers a primary authentication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmDoesNotTriggerTwice.watch : Watch udmDoesNotTriggerTwice where read := onOccasion "has an event that can call for an authentication" udmDoesNotTriggerTwiceCases

def udmNotifiesTheAmfCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["both networks support home network triggered authentication", "it decides to trigger the authentication"], no := ["a primary authentication of the UE is ongoing"], deeds := ["determines the serving AMF of the UE", "sends the AMF a Nudm_UECM_Re-AuthenticationNotification", "gives the SUPI"] }]

/-- The UDM that decided to trigger finds the AMF that serves the UE, and sends it a Nudm_UECM_Re-AuthenticationNotification with the SUPI. -/
abbrev udmNotifiesTheAmf : Rule (SecurityStep "has an event that can call for an authentication") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmNotifiesTheAmfCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("it decides to trigger the authentication", true), ("a primary authentication of the UE is ongoing", false)], deed := "determines the serving AMF of the UE", done := true }
  broken := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("it decides to trigger the authentication", true), ("a primary authentication of the UE is ongoing", false)], deed := "determines the serving AMF of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmNotifiesTheAmf.watch : Watch udmNotifiesTheAmf where read := onOccasion "has an event that can call for an authentication" udmNotifiesTheAmfCases

def udmSelectsOneAmfCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["both networks support home network triggered authentication", "it decides to trigger the authentication", "different AMFs are registered for the two accesses"], no := ["a primary authentication of the UE is ongoing"], deeds := ["selects one AMF"] }]

/-- If one AMF is registered for each access, the UDM selects one of them. -/
abbrev udmSelectsOneAmf : Rule (SecurityStep "has an event that can call for an authentication") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmSelectsOneAmfCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("it decides to trigger the authentication", true), ("different AMFs are registered for the two accesses", true), ("a primary authentication of the UE is ongoing", false)], deed := "selects one AMF", done := true }
  broken := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("it decides to trigger the authentication", true), ("different AMFs are registered for the two accesses", true), ("a primary authentication of the UE is ongoing", false)], deed := "selects one AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmSelectsOneAmf.watch : Watch udmSelectsOneAmf where read := onOccasion "has an event that can call for an authentication" udmSelectsOneAmfCases

def udmDoesNotNotifyTwoCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["both networks support home network triggered authentication", "it decides to trigger the authentication", "different AMFs are registered for the two accesses"], no := ["a primary authentication of the UE is ongoing"], deeds := ["notifies both AMFs"] }]

/-- It does not ask both at once. -/
abbrev udmDoesNotNotifyTwo : Rule (SecurityStep "has an event that can call for an authentication") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmDoesNotNotifyTwoCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("it decides to trigger the authentication", true), ("different AMFs are registered for the two accesses", true), ("a primary authentication of the UE is ongoing", false)], deed := "notifies both AMFs", done := false }
  broken := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true), ("it decides to trigger the authentication", true), ("different AMFs are registered for the two accesses", true), ("a primary authentication of the UE is ongoing", false)], deed := "notifies both AMFs", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmDoesNotNotifyTwo.watch : Watch udmDoesNotNotifyTwo where read := onOccasion "has an event that can call for an authentication" udmDoesNotNotifyTwoCases

def nfMayAskForAuthenticationCases : List SecurityCase :=
  [{ who := ["NF"], so := ["both networks support home network triggered authentication"], deeds := ["sends the UDM a Nudm_UECM_AuthTrigger Request with the SUPI"] }]

/-- An NF such as the AAnF may send the UDM a Nudm_UECM_AuthTrigger Request with the SUPI of the UE. -/
abbrev nfMayAskForAuthentication : Rule (SecurityStep "wants a UE to be authenticated again") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase nfMayAskForAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("both networks support home network triggered authentication", true)], deed := "sends the UDM a Nudm_UECM_AuthTrigger Request with the SUPI", done := true }
  broken := { roles := ["NF"], facts := [("both networks support home network triggered authentication", true)], deed := "sends the UDM a Nudm_UECM_AuthTrigger Request with the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfMayAskForAuthentication.watch : Watch nfMayAskForAuthentication where read := onOccasion "wants a UE to be authenticated again" nfMayAskForAuthenticationCases

def udmMayAcknowledgeCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["both networks support home network triggered authentication"], deeds := ["acknowledges it with a Nudm_UECM_AuthTrigger Response"] }]

/-- The UDM may acknowledge the request of the NF with a response. -/
abbrev udmMayAcknowledge : Rule (SecurityStep "receives a Nudm_UECM_AuthTrigger Request") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayAcknowledgeCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true)], deed := "acknowledges it with a Nudm_UECM_AuthTrigger Response", done := true }
  broken := { roles := ["UDM"], facts := [("both networks support home network triggered authentication", true)], deed := "acknowledges it with a Nudm_UECM_AuthTrigger Response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayAcknowledge.watch : Watch udmMayAcknowledge where read := onOccasion "receives a Nudm_UECM_AuthTrigger Request" udmMayAcknowledgeCases

def amfDecidesCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["decides from its policy and the state of the UE whether to authenticate"] }]

/-- The AMF/SEAF decides whether to authenticate, from its own policy and the state of the UE, such as a handover or an authentication under way. -/
abbrev amfDecides : Rule (SecurityStep "receives a Nudm_UECM_Re-AuthenticationNotification") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase amfDecidesCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "decides from its policy and the state of the UE whether to authenticate", done := true }
  broken := { roles := ["SEAF"], deed := "decides from its policy and the state of the UE whether to authenticate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDecides.watch : Watch amfDecides where read := onOccasion "receives a Nudm_UECM_Re-AuthenticationNotification" amfDecidesCases

def amfAnswersTheNotificationCases : List SecurityCase :=
  [{ who := ["SEAF"], no := ["it can run a primary authentication"], deeds := ["answers with a failure cause"] },
   { who := ["SEAF"], so := ["it can run a primary authentication"], deeds := ["acknowledges the notification"] }]

/-- If it cannot authenticate, the AMF/SEAF answers with a cause of failure; otherwise it acknowledges. -/
abbrev amfAnswersTheNotification : Rule (SecurityStep "receives a Nudm_UECM_Re-AuthenticationNotification") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase amfAnswersTheNotificationCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("it can run a primary authentication", false)], deed := "answers with a failure cause", done := true }
  broken := { roles := ["SEAF"], facts := [("it can run a primary authentication", false)], deed := "answers with a failure cause", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAnswersTheNotification.watch : Watch amfAnswersTheNotification where read := onOccasion "receives a Nudm_UECM_Re-AuthenticationNotification" amfAnswersTheNotificationCases

def amfAnswersTheTruthCases : List SecurityCase :=
  [{ who := ["SEAF"], no := ["it can run a primary authentication"], deeds := ["acknowledges the notification"] },
   { who := ["SEAF"], so := ["it can run a primary authentication"], deeds := ["answers with a failure cause"] }]

/-- It does not acknowledge what it cannot do, nor give a failure for what it can. -/
abbrev amfAnswersTheTruth : Rule (SecurityStep "receives a Nudm_UECM_Re-AuthenticationNotification") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase amfAnswersTheTruthCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("it can run a primary authentication", false)], deed := "acknowledges the notification", done := false }
  broken := { roles := ["SEAF"], facts := [("it can run a primary authentication", false)], deed := "acknowledges the notification", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAnswersTheTruth.watch : Watch amfAnswersTheTruth where read := onOccasion "receives a Nudm_UECM_Re-AuthenticationNotification" amfAnswersTheTruthCases

def amfStartsTheAuthenticationCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["it can run a primary authentication", "it is able to initiate the authentication towards the UE"], deeds := ["starts the primary authentication"] }]

/-- Having acknowledged, the AMF/SEAF starts the primary authentication of 6.1.2. -/
abbrev amfStartsTheAuthentication : Rule (SecurityStep "receives a Nudm_UECM_Re-AuthenticationNotification") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase amfStartsTheAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("it can run a primary authentication", true), ("it is able to initiate the authentication towards the UE", true)], deed := "starts the primary authentication", done := true }
  broken := { roles := ["SEAF"], facts := [("it can run a primary authentication", true), ("it is able to initiate the authentication towards the UE", true)], deed := "starts the primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStartsTheAuthentication.watch : Watch amfStartsTheAuthentication where read := onOccasion "receives a Nudm_UECM_Re-AuthenticationNotification" amfStartsTheAuthenticationCases

def pendingFlagIsSetCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["it can run a primary authentication"], no := ["it is able to initiate the authentication towards the UE"], deeds := ["sets the authentication pending flag"] }]

/-- Having acknowledged, but not able to start the authentication with the UE, for instance since it cannot be reached, the AMF/SEAF sets the authentication pending flag. -/
abbrev pendingFlagIsSet : Rule (SecurityStep "receives a Nudm_UECM_Re-AuthenticationNotification") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase pendingFlagIsSetCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("it can run a primary authentication", true), ("it is able to initiate the authentication towards the UE", false)], deed := "sets the authentication pending flag", done := true }
  broken := { roles := ["SEAF"], facts := [("it can run a primary authentication", true), ("it is able to initiate the authentication towards the UE", false)], deed := "sets the authentication pending flag", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingFlagIsSet.watch : Watch pendingFlagIsSet where read := onOccasion "receives a Nudm_UECM_Re-AuthenticationNotification" pendingFlagIsSetCases

def pendingFlagIsNotSetOtherwiseCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["it can run a primary authentication", "it is able to initiate the authentication towards the UE"], deeds := ["sets the authentication pending flag"] },
   { who := ["SEAF"], no := ["it can run a primary authentication"], deeds := ["sets the authentication pending flag"] }]

/-- The flag is not set when the authentication starts at once, nor when the AMF/SEAF answered with a failure. -/
abbrev pendingFlagIsNotSetOtherwise : Rule (SecurityStep "receives a Nudm_UECM_Re-AuthenticationNotification") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase pendingFlagIsNotSetOtherwiseCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("it can run a primary authentication", true), ("it is able to initiate the authentication towards the UE", true)], deed := "sets the authentication pending flag", done := false }
  broken := { roles := ["SEAF"], facts := [("it can run a primary authentication", true), ("it is able to initiate the authentication towards the UE", true)], deed := "sets the authentication pending flag", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingFlagIsNotSetOtherwise.watch : Watch pendingFlagIsNotSetOtherwise where read := onOccasion "receives a Nudm_UECM_Re-AuthenticationNotification" pendingFlagIsNotSetOtherwiseCases

def udmMayTryTheOtherAmfCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["checks whether another AMF is available over the other access"] },
   { who := ["UDM"], so := ["another AMF is available over the other access"], deeds := ["notifies the other AMF"] }]

/-- After a failure, the UDM may look for an AMF over the other access, and, if there is one, select it and notify it. -/
abbrev udmMayTryTheOtherAmf : Rule (SecurityStep "receives a failure from the notified AMF") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayTryTheOtherAmfCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "checks whether another AMF is available over the other access", done := true }
  broken := { roles := ["UDM"], deed := "checks whether another AMF is available over the other access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayTryTheOtherAmf.watch : Watch udmMayTryTheOtherAmf where read := onOccasion "receives a failure from the notified AMF" udmMayTryTheOtherAmfCases

def udmTriesNoAbsentAmfCases : List SecurityCase :=
  [{ who := ["UDM"], no := ["another AMF is available over the other access"], deeds := ["notifies the other AMF"] }]

/-- Without another AMF, there is none to notify. -/
abbrev udmTriesNoAbsentAmf : Rule (SecurityStep "receives a failure from the notified AMF") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmTriesNoAbsentAmfCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("another AMF is available over the other access", false)], deed := "notifies the other AMF", done := false }
  broken := { roles := ["UDM"], facts := [("another AMF is available over the other access", false)], deed := "notifies the other AMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmTriesNoAbsentAmf.watch : Watch udmTriesNoAbsentAmf where read := onOccasion "receives a failure from the notified AMF" udmTriesNoAbsentAmfCases

def pendingFlagIsCheckedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["checks the authentication pending flag"] },
   { who := ["AMF"], so := ["the authentication pending flag is set", "the authentication is still needed"], deeds := ["authenticates the UE again"] }]

/-- The AMF looks at the flag when the UE comes back to it or can be reached again, and authenticates the UE if this is needed. -/
abbrev pendingFlagIsChecked : Rule (SecurityStep "sees the UE come back or become reachable") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase pendingFlagIsCheckedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "checks the authentication pending flag", done := true }
  broken := { roles := ["AMF"], deed := "checks the authentication pending flag", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingFlagIsChecked.watch : Watch pendingFlagIsChecked where read := onOccasion "sees the UE come back or become reachable" pendingFlagIsCheckedCases

def pendingFlagIsResetCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the authentication pending flag is set"], deeds := ["resets the authentication pending flag"] }]

/-- The AMF resets the flag once the UE has been authenticated again. -/
abbrev pendingFlagIsReset : Rule (SecurityStep "has finished the re-authentication of a UE") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase pendingFlagIsResetCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the authentication pending flag is set", true)], deed := "resets the authentication pending flag", done := true }
  broken := { roles := ["AMF"], facts := [("the authentication pending flag is set", true)], deed := "resets the authentication pending flag", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingFlagIsReset.watch : Watch pendingFlagIsReset where read := onOccasion "has finished the re-authentication of a UE" pendingFlagIsResetCases

def udmMayGoOnCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["runs the procedure that motivated the authentication"] }]

/-- The UDM may run the procedure for which it wanted the authentication, such as steering of roaming or an update of UE parameters. -/
abbrev udmMayGoOn : Rule (SecurityStep "triggered an authentication for a procedure of its own") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayGoOnCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "runs the procedure that motivated the authentication", done := true }
  broken := { roles := ["UDM"], deed := "runs the procedure that motivated the authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayGoOn.watch : Watch udmMayGoOn where read := onOccasion "triggered an authentication for a procedure of its own" udmMayGoOnCases

end FiveG.Security
