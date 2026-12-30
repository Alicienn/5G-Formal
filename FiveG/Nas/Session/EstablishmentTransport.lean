import FiveG.Nas.Session.EstablishmentVocabulary

/-! What the UE transports with the PDU SESSION ESTABLISHMENT REQUEST by the NAS transport procedure: PDU session ID, S-NSSAI, DNN, request type and old PDU session ID, and the start of T3580 (24.501 6.4.1.2). -/
namespace FiveG.Nas

def transportsRequestAndStartsCases : List StepCase :=
  [([buildsEstablishment], [], [transportsSm establishmentRequestName, estTransports sessionIdIe, starts t3580])]

/-- The UE transports the request and the PDU session ID of the PDU session established, handed over, transferred or established as an MA PDU session, by the NAS transport procedure of 5.4.5, and starts T3580. -/
abbrev transportsRequestAndStarts : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportsRequestAndStartsCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true)], deed := transportsSm establishmentRequestName, done := true }
  broken := { facts := [(buildsEstablishment, true)], deed := transportsSm establishmentRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsRequestAndStarts.watch : Watch transportsRequestAndStarts where read := fun es => onlyAbout (transportsRequestAndStartsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def transportsUrspSliceCases : List StepCase :=
  [([buildsEstablishment, newSession, chosenByUrsp, inHomeOrSubscribed], [noSliceToGive], [estTransports "S-NSSAI of the allowed NSSAI matching the URSP rule, else the local configuration or the default URSP rule"]),
   ([buildsEstablishment, newSession, chosenByUrsp, inNonSubscribedSnpnWithUrsp], [noSliceToGive], [estTransports "S-NSSAI of the allowed NSSAI that is in the URSP rule", estTransports "mapped S-NSSAI of that S-NSSAI"]),
   ([buildsEstablishment, newSession, chosenByUrsp, notImsiPlmn], [noSliceToGive], [estTransports "mapped S-NSSAI equal to one of the URSP rule, else of the local configuration or the default URSP rule", estTransports "S-NSSAI of the allowed NSSAI associated with that mapped S-NSSAI"])]

/-- For a new PDU session or MA PDU session chosen by a URSP rule with S-NSSAIs or by local configuration, the UE transports: in the PLMN of its IMSI or its subscribed SNPN, the S-NSSAI of the allowed NSSAI that matches the rule, else the local configuration or the default URSP rule; in a non-subscribed SNPN with a rule of its signalled URSP, the S-NSSAI of the allowed NSSAI in the rule and its mapped S-NSSAI; in another PLMN, the mapped S-NSSAI equal to one of the rule, else of the local configuration or the default URSP rule, and the S-NSSAI of the allowed NSSAI associated with it. -/
abbrev transportsUrspSlice : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportsUrspSliceCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (chosenByUrsp, true), (inHomeOrSubscribed, true), (noSliceToGive, false)], deed := estTransports "S-NSSAI of the allowed NSSAI matching the URSP rule, else the local configuration or the default URSP rule", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (chosenByUrsp, true), (inHomeOrSubscribed, true), (noSliceToGive, false)], deed := estTransports "S-NSSAI of the allowed NSSAI matching the URSP rule, else the local configuration or the default URSP rule", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsUrspSlice.watch : Watch transportsUrspSlice where read := fun es => onlyAbout (transportsUrspSliceCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def transportsRelaySliceCases : List StepCase :=
  [([buildsEstablishment, newSession, chosenForRelay, inHomeOrSubscribed], [noRelaySlice, newMa], [estTransports "S-NSSAI of the allowed NSSAI for the S-NSSAI of the relay parameters"]),
   ([buildsEstablishment, newSession, chosenForRelay, notImsiPlmn], [noRelaySlice, newMa], [estTransports "mapped S-NSSAI for the S-NSSAI of the relay parameters", estTransports "S-NSSAI of the allowed NSSAI associated with that mapped S-NSSAI"])]

/-- For a new PDU session chosen by the PDU session parameters of a 5G ProSe layer-3 UE-to-network relay UE with an S-NSSAI, the UE transports: in the PLMN of its IMSI, the S-NSSAI of the allowed NSSAI for the S-NSSAI of the selected parameters; in another PLMN, the mapped S-NSSAI for it and the S-NSSAI of the allowed NSSAI associated with this one. -/
abbrev transportsRelaySlice : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportsRelaySliceCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (chosenForRelay, true), (inHomeOrSubscribed, true), (noRelaySlice, false), (newMa, false)], deed := estTransports "S-NSSAI of the allowed NSSAI for the S-NSSAI of the relay parameters", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (chosenForRelay, true), (inHomeOrSubscribed, true), (noRelaySlice, false), (newMa, false)], deed := estTransports "S-NSSAI of the allowed NSSAI for the S-NSSAI of the relay parameters", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsRelaySlice.watch : Watch transportsRelaySlice where read := fun es => onlyAbout (transportsRelaySliceCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def transportsPartiallyAllowedSliceCases : List StepCase :=
  [([buildsEstablishment, newSession, chosenByUrsp, withPartiallyAllowed, inHomeOrSubscribed], [noSliceToGive, newMa], [estTransports "S-NSSAI of the partially allowed NSSAI matching the URSP rule, else the local configuration or the default URSP rule"]),
   ([buildsEstablishment, newSession, chosenByUrsp, withPartiallyAllowed, inNonSubscribedSnpnWithUrsp], [noSliceToGive, newMa], [estTransports "S-NSSAI of the partially allowed NSSAI that is in the URSP rule", estTransports "mapped S-NSSAI of that S-NSSAI"]),
   ([buildsEstablishment, newSession, chosenByUrsp, withPartiallyAllowed, notImsiPlmn], [noSliceToGive, newMa], [estTransports "mapped S-NSSAI equal to one of the URSP rule, else of the local configuration or the default URSP rule", estTransports "S-NSSAI of the partially allowed NSSAI associated with that mapped S-NSSAI"])]

/-- With the partially allowed NSSAI and the current TA in the list of TAs of the S-NSSAI, for a new PDU session chosen by a URSP rule or local configuration, the UE transports the S-NSSAI of the partially allowed NSSAI in the same way: matching the rule in the PLMN of its IMSI or its subscribed SNPN; the one in the rule and its mapped S-NSSAI in a non-subscribed SNPN; the mapped S-NSSAI and the S-NSSAI of the partially allowed NSSAI associated with it in another PLMN. -/
abbrev transportsPartiallyAllowedSlice : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportsPartiallyAllowedSliceCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (chosenByUrsp, true), (withPartiallyAllowed, true), (inHomeOrSubscribed, true), (noSliceToGive, false), (newMa, false)], deed := estTransports "S-NSSAI of the partially allowed NSSAI matching the URSP rule, else the local configuration or the default URSP rule", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (chosenByUrsp, true), (withPartiallyAllowed, true), (inHomeOrSubscribed, true), (noSliceToGive, false), (newMa, false)], deed := estTransports "S-NSSAI of the partially allowed NSSAI matching the URSP rule, else the local configuration or the default URSP rule", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsPartiallyAllowedSlice.watch : Watch transportsPartiallyAllowedSlice where read := fun es => onlyAbout (transportsPartiallyAllowedSliceCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def transportsExistingSliceCases : List StepCase :=
  [([buildsEstablishment, estRequestTypeIs existingSession], [sliceNotProvidedByNetwork], [estTransports "S-NSSAI of the allowed NSSAI associated with the PDU session", estTransports "mapped S-NSSAI of the PDU session"])]

/-- With the request type existing PDU session, the UE transports the S-NSSAI of the allowed NSSAI associated with the PDU session and a mapped S-NSSAI, except when the network did not provide the S-NSSAI as 4.6.1 or 6.1.4.2 say. -/
abbrev transportsExistingSlice : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportsExistingSliceCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (estRequestTypeIs existingSession, true), (sliceNotProvidedByNetwork, false)], deed := estTransports "S-NSSAI of the allowed NSSAI associated with the PDU session", done := true }
  broken := { facts := [(buildsEstablishment, true), (estRequestTypeIs existingSession, true), (sliceNotProvidedByNetwork, false)], deed := estTransports "S-NSSAI of the allowed NSSAI associated with the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsExistingSlice.watch : Watch transportsExistingSlice where read := fun es => onlyAbout (transportsExistingSliceCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noSliceWithoutSourceCases : List StepCase :=
  [([buildsEstablishment, chosenByUrsp, noSliceToGive], [], [estTransports sliceIe]),
   ([buildsEstablishment, chosenForRelay, noRelaySlice], [], [estTransports sliceIe])]

/-- When the matching URSP rule has no S-NSSAI, or no rule matches and neither the local configuration nor the default URSP rule has one, or the selected relay parameters have none, the UE provides no S-NSSAI. -/
abbrev noSliceWithoutSource : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noSliceWithoutSourceCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, true), (chosenByUrsp, true), (noSliceToGive, true)], deed := estTransports sliceIe, done := false }
  broken := { facts := [(buildsEstablishment, true), (chosenByUrsp, true), (noSliceToGive, true)], deed := estTransports sliceIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSliceWithoutSource.watch : Watch noSliceWithoutSource where read := fun es => onlyAbout (noSliceWithoutSourceCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def transportsAlternativeSliceCases : List StepCase :=
  [([buildsEstablishment, alternativeExists], [], [estTransports "alternative S-NSSAI of the S-NSSAI to replace"])]

/-- When an alternative S-NSSAI exists for the S-NSSAI or its mapped S-NSSAI, the UE transports the alternative S-NSSAI associated with the S-NSSAI to replace. -/
abbrev transportsAlternativeSlice : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportsAlternativeSliceCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (alternativeExists, true)], deed := estTransports "alternative S-NSSAI of the S-NSSAI to replace", done := true }
  broken := { facts := [(buildsEstablishment, true), (alternativeExists, true)], deed := estTransports "alternative S-NSSAI of the S-NSSAI to replace", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsAlternativeSlice.watch : Watch transportsAlternativeSlice where read := fun es => onlyAbout (transportsAlternativeSliceCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def transportsChosenDnnCases : List StepCase :=
  [([buildsEstablishment, newSession, chosenByUrsp], [ruleWithoutDnn, noRuleMatches], [estTransports "DNN of the matching URSP rule, else of the local configuration or the default URSP rule"]),
   ([buildsEstablishment, newSession, chosenForRelay], [noRelayDnn, newMa], [estTransports "DNN of the relay parameters"]),
   ([buildsEstablishment, estRequestTypeIs existingSession], [], [estTransports "DNN of the PDU session"])]

/-- For a new PDU session or MA PDU session chosen by a URSP rule with DNNs or local configuration, the UE transports a DNN of the matching rule, else of the local configuration or the default URSP rule; chosen by relay parameters with a DNN, that DNN; with the request type existing PDU session, the DNN of the PDU session. -/
abbrev transportsChosenDnn : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportsChosenDnnCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (chosenByUrsp, true), (ruleWithoutDnn, false), (noRuleMatches, false)], deed := estTransports "DNN of the matching URSP rule, else of the local configuration or the default URSP rule", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (chosenByUrsp, true), (ruleWithoutDnn, false), (noRuleMatches, false)], deed := estTransports "DNN of the matching URSP rule, else of the local configuration or the default URSP rule", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsChosenDnn.watch : Watch transportsChosenDnn where read := fun es => onlyAbout (transportsChosenDnnCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noDnnWithoutSourceCases : List StepCase :=
  [([buildsEstablishment, chosenByUrsp, ruleWithoutDnn], [], [estTransports dnnIe]),
   ([buildsEstablishment, chosenByUrsp, noRuleMatches, needsPapChap], [defaultDnnConfigured, appGivesDnn, defaultRuleHasDnn], [estTransports dnnIe]),
   ([buildsEstablishment, chosenByUrsp, noRuleMatches], [needsPapChap, dnnConfigured, appGivesDnn, defaultRuleHasDnn], [estTransports dnnIe]),
   ([buildsEstablishment, chosenForRelay, noRelayDnn], [], [estTransports dnnIe])]

/-- The UE provides no DNN when the matching non-default URSP rule has none; when no non-default rule matches, the UE has no DNN configured for the S-NSSAI, a default DNN for a PAP/CHAP connectivity, and neither the application nor the default URSP rule gives one; when the selected relay parameters have none. -/
abbrev noDnnWithoutSource : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noDnnWithoutSourceCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, true), (chosenByUrsp, true), (ruleWithoutDnn, true)], deed := estTransports dnnIe, done := false }
  broken := { facts := [(buildsEstablishment, true), (chosenByUrsp, true), (ruleWithoutDnn, true)], deed := estTransports dnnIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDnnWithoutSource.watch : Watch noDnnWithoutSource where read := fun es => onlyAbout (noDnnWithoutSourceCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def shouldGiveDefaultDnnCases : List StepCase :=
  [([buildsEstablishment, chosenByUrsp, noRuleMatches, needsPapChap, defaultDnnConfigured], [], [estTransports "default DNN of the S-NSSAI"])]

/-- When no non-default URSP rule matches a connectivity that needs PAP/CHAP, the UE configured with the default DNN for the S-NSSAI should provide it. -/
abbrev shouldGiveDefaultDnn : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldGiveDefaultDnnCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (chosenByUrsp, true), (noRuleMatches, true), (needsPapChap, true), (defaultDnnConfigured, true)], deed := estTransports "default DNN of the S-NSSAI", done := true }
  broken := { facts := [(buildsEstablishment, true), (chosenByUrsp, true), (noRuleMatches, true), (needsPapChap, true), (defaultDnnConfigured, true)], deed := estTransports "default DNN of the S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldGiveDefaultDnn.watch : Watch shouldGiveDefaultDnn where read := fun es => onlyAbout (shouldGiveDefaultDnnCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def usesApplicationDnnCases : List StepCase :=
  [([buildsEstablishment, chosenByUrsp, noRuleMatches, needsPapChap, appGivesDnn], [defaultDnnConfigured], [estTransports "DNN given by the application"]),
   ([buildsEstablishment, chosenByUrsp, noRuleMatches, appGivesDnn], [needsPapChap, dnnConfigured], [estTransports "DNN given by the application"])]

/-- When no non-default URSP rule matches and the application gives a DNN, the UE uses it, if it has no default DNN for the S-NSSAI for a PAP/CHAP connectivity, or no DNN for the S-NSSAI for another one. -/
abbrev usesApplicationDnn : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesApplicationDnnCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (chosenByUrsp, true), (noRuleMatches, true), (needsPapChap, true), (appGivesDnn, true), (defaultDnnConfigured, false)], deed := estTransports "DNN given by the application", done := true }
  broken := { facts := [(buildsEstablishment, true), (chosenByUrsp, true), (noRuleMatches, true), (needsPapChap, true), (appGivesDnn, true), (defaultDnnConfigured, false)], deed := estTransports "DNN given by the application", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesApplicationDnn.watch : Watch usesApplicationDnn where read := fun es => onlyAbout (usesApplicationDnnCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def givesRequestTypeCases : List StepCase :=
  [([buildsEstablishment, newSession], [registeredForEmergency, forEmergencySession, newMa], [estRequestType initialRequest]),
   ([buildsEstablishment, asksHandover], [registeredForEmergency, forEmergencySession], [estRequestType existingSession]),
   ([buildsEstablishment, asksEpsTransfer], [registeredForEmergency, forEmergencySession, pdnIsMaResource], [estRequestType existingSession]),
   ([buildsEstablishment, asksUntrustedTransfer], [registeredForEmergency, forEmergencySession], [estRequestType existingSession]),
   ([buildsEstablishment, newEmergency], [], [estRequestType initialEmergency]),
   ([buildsEstablishment, asksHandover, forEmergencySession], [], [estRequestType existingEmergency]),
   ([buildsEstablishment, asksEpsTransfer, forEmergencySession], [], [estRequestType existingEmergency]),
   ([buildsEstablishment, asksUntrustedTransfer, forEmergencySession], [], [estRequestType existingEmergency]),
   ([buildsEstablishment, newMa], [], [estRequestType maRequest]),
   ([buildsEstablishment, forMaOtherAccess], [], [estRequestType maRequest]),
   ([buildsEstablishment, asksEpsTransfer, pdnIsMaResource], [], [estRequestType maRequest])]

/-- The request type is initial request for a new non-emergency PDU session, and existing PDU session for the handover of a non-emergency PDU session between accesses or the transfer of a PDN connection for non-emergency bearer services, when the UE is not registered for emergency services; initial emergency request for a new emergency PDU session; existing emergency PDU session for the handover or transfer of an emergency one; MA PDU request for a new MA PDU session, user-plane resources over the other access of an MA PDU session, or the transfer at a change from S1 mode to N1 mode of a PDN connection that is a user-plane resource of an MA PDU session. -/
abbrev givesRequestType : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesRequestTypeCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (registeredForEmergency, false), (forEmergencySession, false), (newMa, false)], deed := estRequestType initialRequest, done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (registeredForEmergency, false), (forEmergencySession, false), (newMa, false)], deed := estRequestType initialRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesRequestType.watch : Watch givesRequestType where read := fun es => onlyAbout (givesRequestTypeCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def transportsOldIdCases : List StepCase :=
  [([buildsEstablishment, afterReactivation], [], [estTransports oldSessionIdIe])]

/-- When it establishes after a PDU SESSION MODIFICATION COMMAND with #39 reactivation requested, the UE transports the old PDU session ID, the one of the existing PDU session. -/
abbrev transportsOldId : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportsOldIdCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (afterReactivation, true)], deed := estTransports oldSessionIdIe, done := true }
  broken := { facts := [(buildsEstablishment, true), (afterReactivation, true)], deed := estTransports oldSessionIdIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsOldId.watch : Watch transportsOldId where read := fun es => onlyAbout (transportsOldIdCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noDnnNorSliceForEmergencyCases : List StepCase :=
  [([buildsEstablishment, estRequestTypeIs initialEmergency], [], [estTransports dnnIe, estTransports sliceIe]),
   ([buildsEstablishment, estRequestTypeIs existingEmergency], [], [estTransports dnnIe, estTransports sliceIe]),
   ([buildsEstablishment, registeredForOnboarding], [], [estTransports dnnIe, estTransports sliceIe])]

/-- With the request type initial emergency request or existing emergency PDU session, or when registered for onboarding services in SNPN, the UE transports neither DNN nor S-NSSAI. -/
abbrev noDnnNorSliceForEmergency : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noDnnNorSliceForEmergencyCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, true), (estRequestTypeIs initialEmergency, true)], deed := estTransports dnnIe, done := false }
  broken := { facts := [(buildsEstablishment, true), (estRequestTypeIs initialEmergency, true)], deed := estTransports dnnIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDnnNorSliceForEmergency.watch : Watch noDnnNorSliceForEmergency where read := fun es => onlyAbout (noDnnNorSliceForEmergencyCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

end FiveG.Nas
