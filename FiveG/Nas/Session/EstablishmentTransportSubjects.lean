import FiveG.Nas.Session.EstablishmentTransport
import FiveG.Nas.Story

/-! The subjects of EstablishmentTransport.lean: 5GSM: what the UE transports with the PDU SESSION ESTABLISHMENT REQUEST (24.501 6.4.1.2). -/
namespace FiveG.Nas

def establishmentTransport1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isUe, buildsEstablishment] ++ lack [] ++ on buildsSmRequest [transportsSm establishmentRequestName, estTransports sessionIdIe, starts t3580] ++ ends)
  ++ story 1100 "Est1r1x0" (know [isUe, buildsEstablishment, newSession, chosenByUrsp, inHomeOrSubscribed] ++ lack [noSliceToGive] ++ on buildsSmRequest [estTransports "S-NSSAI of the allowed NSSAI matching the URSP rule, else the local configuration or the default URSP rule"] ++ ends)
  ++ story 1200 "Est1r1x1" (know [isUe, buildsEstablishment, newSession, chosenByUrsp, inNonSubscribedSnpnWithUrsp] ++ lack [noSliceToGive] ++ on buildsSmRequest [estTransports "S-NSSAI of the allowed NSSAI that is in the URSP rule", estTransports "mapped S-NSSAI of that S-NSSAI"] ++ ends)
  ++ story 1300 "Est1r1x2" (know [isUe, buildsEstablishment, newSession, chosenByUrsp, notImsiPlmn] ++ lack [noSliceToGive] ++ on buildsSmRequest [estTransports "mapped S-NSSAI equal to one of the URSP rule, else of the local configuration or the default URSP rule", estTransports "S-NSSAI of the allowed NSSAI associated with that mapped S-NSSAI"] ++ ends)
  ++ story 1400 "Est1r2x0" (know [isUe, buildsEstablishment, newSession, chosenForRelay, inHomeOrSubscribed] ++ lack [noRelaySlice, newMa] ++ on buildsSmRequest [estTransports "S-NSSAI of the allowed NSSAI for the S-NSSAI of the relay parameters"] ++ ends)
  ++ story 1500 "Est1r2x1" (know [isUe, buildsEstablishment, newSession, chosenForRelay, notImsiPlmn] ++ lack [noRelaySlice, newMa] ++ on buildsSmRequest [estTransports "mapped S-NSSAI for the S-NSSAI of the relay parameters", estTransports "S-NSSAI of the allowed NSSAI associated with that mapped S-NSSAI"] ++ ends)
  ++ story 1600 "Est1r3x0" (know [isUe, buildsEstablishment, newSession, chosenByUrsp, withPartiallyAllowed, inHomeOrSubscribed] ++ lack [noSliceToGive, newMa] ++ on buildsSmRequest [estTransports "S-NSSAI of the partially allowed NSSAI matching the URSP rule, else the local configuration or the default URSP rule"] ++ ends)
  ++ story 1700 "Est1r3x1" (know [isUe, buildsEstablishment, newSession, chosenByUrsp, withPartiallyAllowed, inNonSubscribedSnpnWithUrsp] ++ lack [noSliceToGive, newMa] ++ on buildsSmRequest [estTransports "S-NSSAI of the partially allowed NSSAI that is in the URSP rule", estTransports "mapped S-NSSAI of that S-NSSAI"] ++ ends)
  ++ story 1800 "Est1r3x2" (know [isUe, buildsEstablishment, newSession, chosenByUrsp, withPartiallyAllowed, notImsiPlmn] ++ lack [noSliceToGive, newMa] ++ on buildsSmRequest [estTransports "mapped S-NSSAI equal to one of the URSP rule, else of the local configuration or the default URSP rule", estTransports "S-NSSAI of the partially allowed NSSAI associated with that mapped S-NSSAI"] ++ ends)
  ++ story 1900 "Est1r4x0" (know [isUe, buildsEstablishment, estRequestTypeIs existingSession] ++ lack [sliceNotProvidedByNetwork] ++ on buildsSmRequest [estTransports "S-NSSAI of the allowed NSSAI associated with the PDU session", estTransports "mapped S-NSSAI of the PDU session"] ++ ends)
  ++ story 2000 "Est1r5x0" (know [isUe, buildsEstablishment, chosenByUrsp, noSliceToGive] ++ lack [] ++ on buildsSmRequest [] [estTransports sliceIe] ++ ends)
  ++ story 2100 "Est1r5x1" (know [isUe, buildsEstablishment, chosenForRelay, noRelaySlice] ++ lack [] ++ on buildsSmRequest [] [estTransports sliceIe] ++ ends)
  ++ story 2200 "Est1r6x0" (know [isUe, buildsEstablishment, alternativeExists] ++ lack [] ++ on buildsSmRequest [estTransports "alternative S-NSSAI of the S-NSSAI to replace"] ++ ends)
  ++ story 2300 "Est1r7x0" (know [isUe, buildsEstablishment, newSession, chosenByUrsp] ++ lack [ruleWithoutDnn, noRuleMatches] ++ on buildsSmRequest [estTransports "DNN of the matching URSP rule, else of the local configuration or the default URSP rule"] ++ ends)
  ++ story 2400 "Est1r7x1" (know [isUe, buildsEstablishment, newSession, chosenForRelay] ++ lack [noRelayDnn, newMa] ++ on buildsSmRequest [estTransports "DNN of the relay parameters"] ++ ends)
  ++ story 2500 "Est1r7x2" (know [isUe, buildsEstablishment, estRequestTypeIs existingSession] ++ lack [] ++ on buildsSmRequest [estTransports "DNN of the PDU session"] ++ ends)
  ++ story 2600 "Est1r8x0" (know [isUe, buildsEstablishment, chosenByUrsp, ruleWithoutDnn] ++ lack [] ++ on buildsSmRequest [] [estTransports dnnIe] ++ ends)
  ++ story 2700 "Est1r8x1" (know [isUe, buildsEstablishment, chosenByUrsp, noRuleMatches, needsPapChap] ++ lack [defaultDnnConfigured, appGivesDnn, defaultRuleHasDnn] ++ on buildsSmRequest [] [estTransports dnnIe] ++ ends)
  ++ story 2800 "Est1r8x2" (know [isUe, buildsEstablishment, chosenByUrsp, noRuleMatches] ++ lack [needsPapChap, dnnConfigured, appGivesDnn, defaultRuleHasDnn] ++ on buildsSmRequest [] [estTransports dnnIe] ++ ends)
  ++ story 2900 "Est1r8x3" (know [isUe, buildsEstablishment, chosenForRelay, noRelayDnn] ++ lack [] ++ on buildsSmRequest [] [estTransports dnnIe] ++ ends)

def establishmentTransport1Subject : Subject where
  title := "5GSM: what the UE transports with the PDU SESSION ESTABLISHMENT REQUEST, part 1"
  members := [⟨transportsRequestAndStarts.watch⟩, ⟨transportsUrspSlice.watch⟩, ⟨transportsRelaySlice.watch⟩, ⟨transportsPartiallyAllowedSlice.watch⟩, ⟨transportsExistingSlice.watch⟩, ⟨noSliceWithoutSource.watch⟩, ⟨transportsAlternativeSlice.watch⟩, ⟨transportsChosenDnn.watch⟩, ⟨noDnnWithoutSource.watch⟩]
  scenario := establishmentTransport1Scenario
  together := Or.inr (by decide +kernel)

def establishmentTransport2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isUe, buildsEstablishment, chosenByUrsp, noRuleMatches, needsPapChap, defaultDnnConfigured] ++ lack [] ++ on buildsSmRequest [estTransports "default DNN of the S-NSSAI"] ++ ends)
  ++ story 1100 "Est2r1x0" (know [isUe, buildsEstablishment, chosenByUrsp, noRuleMatches, needsPapChap, appGivesDnn] ++ lack [defaultDnnConfigured] ++ on buildsSmRequest [estTransports "DNN given by the application"] ++ ends)
  ++ story 1200 "Est2r1x1" (know [isUe, buildsEstablishment, chosenByUrsp, noRuleMatches, appGivesDnn] ++ lack [needsPapChap, dnnConfigured] ++ on buildsSmRequest [estTransports "DNN given by the application"] ++ ends)
  ++ story 1300 "Est2r2x0" (know [isUe, buildsEstablishment, newSession] ++ lack [registeredForEmergency, forEmergencySession, newMa] ++ on buildsSmRequest [estRequestType initialRequest] ++ ends)
  ++ story 1400 "Est2r2x1" (know [isUe, buildsEstablishment, asksHandover] ++ lack [registeredForEmergency, forEmergencySession] ++ on buildsSmRequest [estRequestType existingSession] ++ ends)
  ++ story 1500 "Est2r2x2" (know [isUe, buildsEstablishment, asksEpsTransfer] ++ lack [registeredForEmergency, forEmergencySession, pdnIsMaResource] ++ on buildsSmRequest [estRequestType existingSession] ++ ends)
  ++ story 1600 "Est2r2x3" (know [isUe, buildsEstablishment, asksUntrustedTransfer] ++ lack [registeredForEmergency, forEmergencySession] ++ on buildsSmRequest [estRequestType existingSession] ++ ends)
  ++ story 1700 "Est2r2x4" (know [isUe, buildsEstablishment, newEmergency] ++ lack [] ++ on buildsSmRequest [estRequestType initialEmergency] ++ ends)
  ++ story 1800 "Est2r2x5" (know [isUe, buildsEstablishment, asksHandover, forEmergencySession] ++ lack [] ++ on buildsSmRequest [estRequestType existingEmergency] ++ ends)
  ++ story 1900 "Est2r2x6" (know [isUe, buildsEstablishment, asksEpsTransfer, forEmergencySession] ++ lack [] ++ on buildsSmRequest [estRequestType existingEmergency] ++ ends)
  ++ story 2000 "Est2r2x7" (know [isUe, buildsEstablishment, asksUntrustedTransfer, forEmergencySession] ++ lack [] ++ on buildsSmRequest [estRequestType existingEmergency] ++ ends)
  ++ story 2100 "Est2r2x8" (know [isUe, buildsEstablishment, newMa] ++ lack [] ++ on buildsSmRequest [estRequestType maRequest] ++ ends)
  ++ story 2200 "Est2r2x9" (know [isUe, buildsEstablishment, forMaOtherAccess] ++ lack [] ++ on buildsSmRequest [estRequestType maRequest] ++ ends)
  ++ story 2300 "Est2r2x10" (know [isUe, buildsEstablishment, asksEpsTransfer, pdnIsMaResource] ++ lack [] ++ on buildsSmRequest [estRequestType maRequest] ++ ends)
  ++ story 2400 "Est2r3x0" (know [isUe, buildsEstablishment, afterReactivation] ++ lack [] ++ on buildsSmRequest [estTransports oldSessionIdIe] ++ ends)
  ++ story 2500 "Est2r4x0" (know [isUe, buildsEstablishment, estRequestTypeIs initialEmergency] ++ lack [] ++ on buildsSmRequest [] [estTransports dnnIe, estTransports sliceIe] ++ ends)
  ++ story 2600 "Est2r4x1" (know [isUe, buildsEstablishment, estRequestTypeIs existingEmergency] ++ lack [] ++ on buildsSmRequest [] [estTransports dnnIe, estTransports sliceIe] ++ ends)
  ++ story 2700 "Est2r4x2" (know [isUe, buildsEstablishment, registeredForOnboarding] ++ lack [] ++ on buildsSmRequest [] [estTransports dnnIe, estTransports sliceIe] ++ ends)

def establishmentTransport2Subject : Subject where
  title := "5GSM: what the UE transports with the PDU SESSION ESTABLISHMENT REQUEST, part 2"
  members := [⟨shouldGiveDefaultDnn.watch⟩, ⟨usesApplicationDnn.watch⟩, ⟨givesRequestType.watch⟩, ⟨transportsOldId.watch⟩, ⟨noDnnNorSliceForEmergency.watch⟩]
  scenario := establishmentTransport2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
