import FiveG.Security.Pairs
import FiveG.Security.MobilePairs

/-! Rules on single sentences of 33.501 that the other files of this folder do not state: mostly what a condition excludes. Each stands beside the rules on the same occasion, and each is compared with them here. -/
namespace FiveG.Security

def usimTellsWhyItRefusedCases : List SecurityCase :=
  [{ who := ["USIM"], deeds := ["tells the ME the reason of the failure"] },
   { who := ["USIM"], so := ["it is a synchronisation failure"], deeds := ["gives the ME the AUTS"] }]

/-- For EAP-AKA' as for 5G AKA, a USIM that does not accept AUTN tells the ME why, and for a synchronisation failure gives it the AUTS: 6.1.3.1 sends the USIM and the ME to 6.1.3.3 for this. -/
abbrev usimTellsWhyItRefused : Rule (SecurityStep "refuses AUTN during EAP-AKA'") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase usimTellsWhyItRefusedCases
  demands x := x.done = true
  respected := { roles := ["USIM"], deed := "tells the ME the reason of the failure", done := true }
  broken := { roles := ["USIM"], deed := "tells the ME the reason of the failure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimTellsWhyItRefused.watch : Watch usimTellsWhyItRefused where read := onOccasion "refuses AUTN during EAP-AKA'" usimTellsWhyItRefusedCases

def meHandlesTheRefusedChallengeCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["proceeds as RFC 4187 and RFC 5448 say for this failure"] }]

/-- The ME whose USIM refused AUTN during EAP-AKA' goes on as 6.1.3.3 says for this method, that is, as the RFCs of EAP-AKA and EAP-AKA' do. -/
abbrev meHandlesTheRefusedChallenge : Rule (SecurityStep "learns from its USIM that AUTN was refused during EAP-AKA'") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meHandlesTheRefusedChallengeCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "proceeds as RFC 4187 and RFC 5448 say for this failure", done := true }
  broken := { roles := ["ME"], deed := "proceeds as RFC 4187 and RFC 5448 say for this failure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meHandlesTheRefusedChallenge.watch : Watch meHandlesTheRefusedChallenge where read := onOccasion "learns from its USIM that AUTN was refused during EAP-AKA'" meHandlesTheRefusedChallengeCases

def ueWaitsForTheSecurityModeCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it has received a valid NAS SECURITY MODE COMMAND for the new context"], deeds := ["considers the authentication successful"] }]

/-- With 5G AKA, the UE does not take the authentication for successful as long as no valid NAS SECURITY MODE COMMAND has come for the new context. -/
abbrev ueWaitsForTheSecurityMode : Rule (SecurityStep "has answered the challenge of a 5G AKA") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueWaitsForTheSecurityModeCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it has received a valid NAS SECURITY MODE COMMAND for the new context", false)], deed := "considers the authentication successful", done := false }
  broken := { roles := ["UE"], facts := [("it has received a valid NAS SECURITY MODE COMMAND for the new context", false)], deed := "considers the authentication successful", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueWaitsForTheSecurityMode.watch : Watch ueWaitsForTheSecurityMode where read := onOccasion "has answered the challenge of a 5G AKA" ueWaitsForTheSecurityModeCases

def failedAuthenticationActivatesNothingCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["5G AKA is used"], no := ["the AUSF indicates success"], deeds := ["takes the partial native context of this authentication into use by a NAS security mode command procedure"] }]

/-- Without the word of the AUSF that the 5G AKA succeeded, the AMF starts no NAS security mode command procedure to take into use the partial native context that this authentication would have given. -/
abbrev failedAuthenticationActivatesNothing : Rule (SecurityStep "receives the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase failedAuthenticationActivatesNothingCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("5G AKA is used", true), ("the AUSF indicates success", false)], deed := "takes the partial native context of this authentication into use by a NAS security mode command procedure", done := false }
  broken := { roles := ["AMF"], facts := [("5G AKA is used", true), ("the AUSF indicates success", false)], deed := "takes the partial native context of this authentication into use by a NAS security mode command procedure", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedAuthenticationActivatesNothing.watch : Watch failedAuthenticationActivatesNothing where read := onOccasion "receives the result of an authentication from the AUSF" failedAuthenticationActivatesNothingCases

def tamperResistanceCanBeAssessedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["lets its tamper-resistant hardware be assessed against the security requirements of this hardware"] }]

/-- The component that resists tampering can be submitted to an evaluation of its security, against the requirements that hold for it. By which scheme is not said. -/
abbrev tamperResistanceCanBeAssessed : Rule (SecurityStep "holds subscription credentials") where
  sources := [⟨"33.501", "5.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tamperResistanceCanBeAssessedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "lets its tamper-resistant hardware be assessed against the security requirements of this hardware", done := true }
  broken := { roles := ["UE"], deed := "lets its tamper-resistant hardware be assessed against the security requirements of this hardware", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tamperResistanceCanBeAssessed.watch : Watch tamperResistanceCanBeAssessed where read := onOccasion "holds subscription credentials" tamperResistanceCanBeAssessedCases

def interconnectionStaysLightCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has little effect on the network elements of 3GPP and adds little to them", "uses standard security protocols", "takes performance and overhead into account", "takes the operation of key management into account"] }]

/-- The security between two core networks is designed to change the network elements of 3GPP as little as it can, with standard protocols, and with regard to performance, to overhead and to the way in which keys are managed in operation. -/
abbrev interconnectionStaysLight : Rule (SecurityStep "declares how its security towards other core networks is designed") where
  sources := [⟨"33.501", "5.9.3.1"⟩]
  strength := .should
  actors := ["SEPP"]
  applies x := x.inCase interconnectionStaysLightCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "has little effect on the network elements of 3GPP and adds little to them", done := true }
  broken := { roles := ["SEPP"], deed := "has little effect on the network elements of 3GPP and adds little to them", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interconnectionStaysLight.watch : Watch interconnectionStaysLight where read := onOccasion "declares how its security towards other core networks is designed" interconnectionStaysLightCases

def gutiIsNotRejectedAtOnceCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used", "the UE used its 5G-GUTI in the initial NAS message"], no := ["the AUSF indicates success", "the UE used its SUCI in the initial NAS message", "the UE has given its SUCI since"], deeds := ["sends an AUTHENTICATION REJECT"] },
   { who := ["SEAF"], so := ["5G AKA is used", "the UE used its 5G-GUTI in the initial NAS message"], no := ["HRES* and HXRES* are equal", "the UE used its SUCI in the initial NAS message", "the UE has given its SUCI since"], deeds := ["sends an AUTHENTICATION REJECT"] }]

/-- A UE that had named itself with its 5G-GUTI is not rejected at once when RES* was found wrong: the SEAF has to ask it for its SUCI first. -/
abbrev gutiIsNotRejectedAtOnce : Rule (SecurityStep "receives the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase gutiIsNotRejectedAtOnceCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the UE used its 5G-GUTI in the initial NAS message", true), ("the AUSF indicates success", false), ("the UE used its SUCI in the initial NAS message", false), ("the UE has given its SUCI since", false)], deed := "sends an AUTHENTICATION REJECT", done := false }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the UE used its 5G-GUTI in the initial NAS message", true), ("the AUSF indicates success", false), ("the UE used its SUCI in the initial NAS message", false), ("the UE has given its SUCI since", false)], deed := "sends an AUTHENTICATION REJECT", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gutiIsNotRejectedAtOnce.watch : Watch gutiIsNotRejectedAtOnce where read := onOccasion "receives the result of an authentication from the AUSF" gutiIsNotRejectedAtOnceCases

def udmMayHaveAnAuthenticationPolicyCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["holds a policy of the operator that says when to trigger a primary authentication"] }]

/-- The operator may configure in the UDM, beforehand, a policy by which it determines when to trigger a primary authentication. -/
abbrev udmMayHaveAnAuthenticationPolicy : Rule (SecurityStep "is configured for home network triggered authentication") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayHaveAnAuthenticationPolicyCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "holds a policy of the operator that says when to trigger a primary authentication", done := true }
  broken := { roles := ["UDM"], deed := "holds a policy of the operator that says when to trigger a primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayHaveAnAuthenticationPolicy.watch : Watch udmMayHaveAnAuthenticationPolicy where read := onOccasion "is configured for home network triggered authentication" udmMayHaveAnAuthenticationPolicyCases

def nhIsDerivedByTheFunctionOfA10Cases : List SecurityCase :=
  [{ who := ["ME", "AMF"], deeds := ["derives NH from KAMF with the function of A.10"] }]

/-- The ME and the AMF derive NH, which gives forward security, each in the way of A.10. -/
abbrev nhIsDerivedByTheFunctionOfA10 : Rule (SecurityStep "derives an NH") where
  sources := [⟨"33.501", "6.2.1"⟩]
  strength := .must
  actors := ["ME", "UE", "AMF"]
  applies x := x.inCase nhIsDerivedByTheFunctionOfA10Cases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "derives NH from KAMF with the function of A.10", done := true }
  broken := { roles := ["ME"], deed := "derives NH from KAMF with the function of A.10", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nhIsDerivedByTheFunctionOfA10.watch : Watch nhIsDerivedByTheFunctionOfA10 where read := onOccasion "derives an NH" nhIsDerivedByTheFunctionOfA10Cases

def keysUnderKamfUseTheFunctionsOfAnnexACases : List SecurityCase :=
  [{ who := ["UE", "AMF", "NG-RAN"], deeds := ["uses the key derivation function that Annex A gives for this key"] }]

/-- KNASint and KNASenc, KgNB and the keys of RRC and of user data below it are derived with the functions of Annex A, each with its own. -/
abbrev keysUnderKamfUseTheFunctionsOfAnnexA : Rule (SecurityStep "derives a key of NAS or of the access stratum from a KAMF") where
  sources := [⟨"33.501", "6.2.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase keysUnderKamfUseTheFunctionsOfAnnexACases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the key derivation function that Annex A gives for this key", done := true }
  broken := { roles := ["UE"], deed := "uses the key derivation function that Annex A gives for this key", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keysUnderKamfUseTheFunctionsOfAnnexA.watch : Watch keysUnderKamfUseTheFunctionsOfAnnexA where read := onOccasion "derives a key of NAS or of the access stratum from a KAMF" keysUnderKamfUseTheFunctionsOfAnnexACases

def contextsStayOutOfTheMeCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM supports 5G parameters storage"], deeds := ["stores both contexts in the non-volatile memory of the ME"] }]

/-- When the USIM can store the 5G parameters, the two contexts have their place there, and the ME does not put them in its own non-volatile memory instead. -/
abbrev contextsStayOutOfTheMe : Rule (SecurityStep "is registered in two PLMNs over two accesses") where
  sources := [⟨"33.501", "6.3.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase contextsStayOutOfTheMeCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("the USIM supports 5G parameters storage", true)], deed := "stores both contexts in the non-volatile memory of the ME", done := false }
  broken := { roles := ["ME"], facts := [("the USIM supports 5G parameters storage", true)], deed := "stores both contexts in the non-volatile memory of the ME", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextsStayOutOfTheMe.watch : Watch contextsStayOutOfTheMe where read := onOccasion "is registered in two PLMNs over two accesses" contextsStayOutOfTheMeCases

def currentContextIsKeptCases : List SecurityCase :=
  [{ who := ["ME"], so := ["a current 5G NAS security context is available in the ME"], deeds := ["retrieves the native context from the USIM", "retrieves the native context from its non-volatile memory"] }]

/-- A ME that has a current 5G NAS security context does not take back the stored one: this is for a ME without a current context. -/
abbrev currentContextIsKept : Rule (SecurityStep "starts to leave RM-DEREGISTERED in order to register") where
  sources := [⟨"33.501", "6.8.1.1.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase currentContextIsKeptCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("a current 5G NAS security context is available in the ME", true)], deed := "retrieves the native context from the USIM", done := false }
  broken := { roles := ["ME"], facts := [("a current 5G NAS security context is available in the ME", true)], deed := "retrieves the native context from the USIM", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentContextIsKept.watch : Watch currentContextIsKept where read := onProtectedOccasion "starts to leave RM-DEREGISTERED in order to register" currentContextIsKeptCases

def bearersNeedAReasonCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["downlink user data or signalling is pending"], deeds := ["initiates the protection of radio bearers"] }]

/-- When the REGISTRATION REQUEST asks for no PDU session and nothing waits for the UE, neither user data nor signalling, the AMF does not set up protected radio bearers. -/
abbrev bearersNeedAReason : Rule (SecurityStep "receives a REGISTRATION REQUEST that asks for no PDU session to be re-activated") where
  sources := [⟨"33.501", "6.8.1.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase bearersNeedAReasonCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("downlink user data or signalling is pending", false)], deed := "initiates the protection of radio bearers", done := false }
  broken := { roles := ["AMF"], facts := [("downlink user data or signalling is pending", false)], deed := "initiates the protection of radio bearers", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearersNeedAReason.watch : Watch bearersNeedAReason where read := onProtectedOccasion "receives a REGISTRATION REQUEST that asks for no PDU session to be re-activated" bearersNeedAReasonCases

def contextsComeFromTheHomeNetworkCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["has established each context by a successful primary authentication with the home PLMN"] }]

/-- Behind each of the two contexts there is a primary authentication of its own that succeeded, and that was run with the home PLMN. -/
abbrev contextsComeFromTheHomeNetwork : Rule (SecurityStep "is registered in two PLMNs over two accesses") where
  sources := [⟨"33.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase contextsComeFromTheHomeNetworkCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "has established each context by a successful primary authentication with the home PLMN", done := true }
  broken := { roles := ["UE"], deed := "has established each context by a successful primary authentication with the home PLMN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextsComeFromTheHomeNetwork.watch : Watch contextsComeFromTheHomeNetwork where read := onOccasion "is registered in two PLMNs over two accesses" contextsComeFromTheHomeNetworkCases

def pathSwitchWaitsForTheUeCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["the handover signalling with the UE is completed"], deeds := ["sends a NGAP PATH SWITCH REQUEST to the AMF"] }]

/-- As long as the handover signalling with the UE is not completed, the target node does not send the PATH SWITCH REQUEST. -/
abbrev pathSwitchWaitsForTheUe : Rule (SecurityStep "runs an Xn handover as the target node") where
  sources := [⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase pathSwitchWaitsForTheUeCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("the handover signalling with the UE is completed", false)], deed := "sends a NGAP PATH SWITCH REQUEST to the AMF", done := false }
  broken := { roles := ["NG-RAN"], facts := [("the handover signalling with the UE is completed", false)], deed := "sends a NGAP PATH SWITCH REQUEST to the AMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSwitchWaitsForTheUe.watch : Watch pathSwitchWaitsForTheUe where read := onProtectedOccasion "runs an Xn handover as the target node" pathSwitchWaitsForTheUeCases

def authenticatedRefreshIsCarriedThroughCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sets the uplink and downlink NAS COUNTs back", "derives new NAS keys from the new KAMF for the algorithms in use", "activates the new KAMF by a NAS SMC procedure"] }]

/-- An AMF that chose a primary authentication to refresh the NAS keys does with the new KAMF what it does after a horizontal derivation: it sets the NAS COUNTs back, derives new NAS keys for the algorithms in use, and activates the new KAMF by a NAS security mode command procedure. -/
abbrev authenticatedRefreshIsCarriedThrough : Rule (SecurityStep "has a new KAMF from the primary authentication that it ran to refresh the NAS keys") where
  sources := [⟨"33.501", "6.9.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase authenticatedRefreshIsCarriedThroughCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sets the uplink and downlink NAS COUNTs back", done := true }
  broken := { roles := ["AMF"], deed := "sets the uplink and downlink NAS COUNTs back", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticatedRefreshIsCarriedThrough.watch : Watch authenticatedRefreshIsCarriedThrough where read := onOccasion "has a new KAMF from the primary authentication that it ran to refresh the NAS keys" authenticatedRefreshIsCarriedThroughCases

def kamfDependsOnTheAbbaCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["takes as input the ABBA parameter that the SEAF provided"] },
   { who := ["SEAF"], deeds := ["takes as input the ABBA parameter that it provides to the UE"] }]

/-- The ABBA parameter is an input of the derivation of KAMF, on both sides: the UE takes the one that the SEAF provided, whatever its value. -/
abbrev kamfDependsOnTheAbba : Rule (SecurityStep "derives KAMF from KSEAF") where
  sources := [⟨"33.501", "A.7.1"⟩]
  strength := .must
  actors := ["UE", "ME", "SEAF"]
  applies x := x.inCase kamfDependsOnTheAbbaCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "takes as input the ABBA parameter that the SEAF provided", done := true }
  broken := { roles := ["ME"], deed := "takes as input the ABBA parameter that the SEAF provided", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kamfDependsOnTheAbba.watch : Watch kamfDependsOnTheAbba where read := onOccasion "derives KAMF from KSEAF" kamfDependsOnTheAbbaCases

def lengthOnlyCutsTheKeystreamCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN", "AMF"], deeds := ["obtains the same bits as in the other one, as far as the shorter goes"] }]

/-- LENGTH says how long the keystream is and has no other effect: with the same KEY, COUNT, BEARER and DIRECTION, a shorter keystream is the beginning of a longer one. -/
abbrev lengthOnlyCutsTheKeystream : Rule (SecurityStep "generates a keystream for which another one differs in LENGTH only") where
  sources := [⟨"33.501", "D.2.1.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase lengthOnlyCutsTheKeystreamCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "obtains the same bits as in the other one, as far as the shorter goes", done := true }
  broken := { roles := ["UE"], deed := "obtains the same bits as in the other one, as far as the shorter goes", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lengthOnlyCutsTheKeystream.watch : Watch lengthOnlyCutsTheKeystream where read := onOccasion "generates a keystream for which another one differs in LENGTH only" lengthOnlyCutsTheKeystreamCases

/-! ## Pairs -/

theorem seafMakesKamf_or_failedAuthenticationActivatesNothing : Apart seafMakesKamf failedAuthenticationActivatesNothing := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failureGivesNoKamf_or_failedAuthenticationActivatesNothing : Apart failureGivesNoKamf failedAuthenticationActivatesNothing := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem securityModeFollowsSuccess_or_failedAuthenticationActivatesNothing : Apart securityModeFollowsSuccess failedAuthenticationActivatesNothing := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failureIsAnswered_or_failedAuthenticationActivatesNothing : Apart failureIsAnswered failedAuthenticationActivatesNothing := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem rejectionNeedsAFailure_or_failedAuthenticationActivatesNothing : Apart rejectionNeedsAFailure failedAuthenticationActivatesNothing := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem anotherAttemptMayFollow_or_failedAuthenticationActivatesNothing : Apart anotherAttemptMayFollow failedAuthenticationActivatesNothing := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem credentialsAreInTamperResistantHardware_or_tamperResistanceCanBeAssessed : Apart credentialsAreInTamperResistantHardware tamperResistanceCanBeAssessed := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem longTermKeyIsNeverClearOutside_or_tamperResistanceCanBeAssessed : Apart longTermKeyIsNeverClearOutside tamperResistanceCanBeAssessed := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem seafMakesKamf_or_gutiIsNotRejectedAtOnce : Apart seafMakesKamf gutiIsNotRejectedAtOnce := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failureGivesNoKamf_or_gutiIsNotRejectedAtOnce : Apart failureGivesNoKamf gutiIsNotRejectedAtOnce := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem securityModeFollowsSuccess_or_gutiIsNotRejectedAtOnce : Apart securityModeFollowsSuccess gutiIsNotRejectedAtOnce := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failureIsAnswered_or_gutiIsNotRejectedAtOnce : Apart failureIsAnswered gutiIsNotRejectedAtOnce := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem rejectionNeedsAFailure_or_gutiIsNotRejectedAtOnce : Apart rejectionNeedsAFailure gutiIsNotRejectedAtOnce := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem anotherAttemptMayFollow_or_gutiIsNotRejectedAtOnce : Apart anotherAttemptMayFollow gutiIsNotRejectedAtOnce := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failedAuthenticationActivatesNothing_or_gutiIsNotRejectedAtOnce : Apart failedAuthenticationActivatesNothing gutiIsNotRejectedAtOnce := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem twoNetworksHaveTwoContexts_or_contextsStayOutOfTheMe : Apart twoNetworksHaveTwoContexts contextsStayOutOfTheMe := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem twoContextsAreStored_or_contextsStayOutOfTheMe : Apart twoContextsAreStored contextsStayOutOfTheMe := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem eachContextIsComplete_or_contextsStayOutOfTheMe : Apart eachContextIsComplete contextsStayOutOfTheMe := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mechanismsApplyOnEachAccess_or_contextsStayOutOfTheMe : Apart mechanismsApplyOnEachAccess contextsStayOutOfTheMe := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem storedContextIsRetrieved_or_currentContextIsKept : Apart storedContextIsRetrieved currentContextIsKept := ⟨fun _ => casesApart (by decide +kernel)⟩
def invalidContextIsNotRetrieved_and_currentContextIsKept : Agree invalidContextIsNotRetrieved currentContextIsKept := ⟨{ roles := ["ME"], facts := [("the USIM supports RM parameters storage", true), ("the context stored on the USIM is marked as valid", false), ("a current 5G NAS security context is available in the ME", true)], deed := "retrieves the native context from the USIM", done := false }, (by show (_ ∧ _) ∧ _ ∧ _; exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩)⟩
theorem storedContextBecomesInvalid_or_currentContextIsKept : Apart storedContextBecomesInvalid currentContextIsKept := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem amfMayStartTheBearers_or_bearersNeedAReason : Apart amfMayStartTheBearers bearersNeedAReason := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem twoNetworksHaveTwoContexts_or_contextsComeFromTheHomeNetwork : Apart twoNetworksHaveTwoContexts contextsComeFromTheHomeNetwork := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem twoContextsAreStored_or_contextsComeFromTheHomeNetwork : Apart twoContextsAreStored contextsComeFromTheHomeNetwork := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem eachContextIsComplete_or_contextsComeFromTheHomeNetwork : Apart eachContextIsComplete contextsComeFromTheHomeNetwork := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mechanismsApplyOnEachAccess_or_contextsComeFromTheHomeNetwork : Apart mechanismsApplyOnEachAccess contextsComeFromTheHomeNetwork := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem contextsStayOutOfTheMe_or_contextsComeFromTheHomeNetwork : Apart contextsStayOutOfTheMe contextsComeFromTheHomeNetwork := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem targetUsesTheKeyAsItCame_or_pathSwitchWaitsForTheUe : Apart targetUsesTheKeyAsItCame pathSwitchWaitsForTheUe := ⟨fun _ => casesApart (by decide +kernel)⟩

/-! ## Subjects -/

def clauseSecuritySubject1 : Subject where
  title := "5G security: what single sentences add on requirements and authentication (33.501)"
  members := [⟨usimTellsWhyItRefused.watch⟩, ⟨meHandlesTheRefusedChallenge.watch⟩, ⟨ueWaitsForTheSecurityMode.watch⟩, ⟨failedAuthenticationActivatesNothing.watch⟩, ⟨tamperResistanceCanBeAssessed.watch⟩, ⟨interconnectionStaysLight.watch⟩, ⟨gutiIsNotRejectedAtOnce.watch⟩, ⟨udmMayHaveAnAuthenticationPolicy.watch⟩, ⟨nhIsDerivedByTheFunctionOfA10.watch⟩]
  scenario := securityCourse 1 usimTellsWhyItRefused.respected ++
    securityCourse 2 meHandlesTheRefusedChallenge.respected ++
    securityCourse 3 ueWaitsForTheSecurityMode.respected ++
    securityCourse 4 failedAuthenticationActivatesNothing.respected ++
    securityCourse 5 tamperResistanceCanBeAssessed.respected ++
    securityCourse 6 interconnectionStaysLight.respected ++
    securityCourse 7 gutiIsNotRejectedAtOnce.respected ++
    securityCourse 8 udmMayHaveAnAuthenticationPolicy.respected ++
    securityCourse 9 nhIsDerivedByTheFunctionOfA10.respected
  together := Or.inr (by decide +kernel)

def clauseSecuritySubject2 : Subject where
  title := "5G security: what single sentences add on contexts and keys (33.501)"
  members := [⟨keysUnderKamfUseTheFunctionsOfAnnexA.watch⟩, ⟨contextsStayOutOfTheMe.watch⟩, ⟨currentContextIsKept.watch⟩, ⟨bearersNeedAReason.watch⟩, ⟨contextsComeFromTheHomeNetwork.watch⟩, ⟨pathSwitchWaitsForTheUe.watch⟩, ⟨authenticatedRefreshIsCarriedThrough.watch⟩, ⟨kamfDependsOnTheAbba.watch⟩, ⟨lengthOnlyCutsTheKeystream.watch⟩]
  scenario := securityCourse 1 keysUnderKamfUseTheFunctionsOfAnnexA.respected ++
    securityCourse 2 contextsStayOutOfTheMe.respected ++
    securityCourse 3 currentContextIsKept.respected ++
    securityCourse 4 bearersNeedAReason.respected ++
    securityCourse 5 contextsComeFromTheHomeNetwork.respected ++
    securityCourse 6 pathSwitchWaitsForTheUe.respected ++
    securityCourse 7 authenticatedRefreshIsCarriedThrough.respected ++
    securityCourse 8 kamfDependsOnTheAbba.respected ++
    securityCourse 9 lengthOnlyCutsTheKeystream.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
