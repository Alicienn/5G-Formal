import FiveG.Nas.Reading

/-! When the network de-registers a UE, and what its DEREGISTRATION REQUEST says (24.501 5.5.2.1, 5.5.2.3.1, 5.5.2.3.5 g, 8.2.14.2 to 8.2.14.11). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## Occasions -/

/-- If the network needs to inform the UE that it is deregistered over an access where it is registered, it invokes the de-registration procedure by sending a DEREGISTRATION REQUEST, unless the UE has an emergency PDU session. -/
abbrev informsUe : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is toBeInformed ∧ (∃ a ∈ Access.all, x.is (registered a)) ∧ ¬ x.is hasEmergency ∧ ¬ x.is underWay ∧ x.concerns [comesToSend networkRequestName]
  demands x := x.done = true
  respected := { facts := [(toBeInformed, true), (registered .gpp, true)], reason := otherNetworkReason, deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(toBeInformed, true), (registered .gpp, true)], reason := otherNetworkReason, deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informsUe.watch : Watch informsUe where read := networkSteps toDeregister

/-- If the network informs the UE that it should re-register, it invokes the de-registration procedure by sending a DEREGISTRATION REQUEST, unless the UE has an emergency PDU session. -/
abbrev informsOfReregistration : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is reregistrationNeeded ∧ (∃ a ∈ Access.all, x.is (registered a)) ∧ ¬ x.is hasEmergency ∧ ¬ x.is underWay ∧ x.concerns [comesToSend networkRequestName]
  demands x := x.done = true
  respected := { facts := [(reregistrationNeeded, true), (registered .gpp, true)], reason := otherNetworkReason, deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(reregistrationNeeded, true), (registered .gpp, true)], reason := otherNetworkReason, deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informsOfReregistration.watch : Watch informsOfReregistration where read := networkSteps toDeregister

/-- If the network requests the de-registration of a UE that has an emergency PDU session, the AMF does not send a DEREGISTRATION REQUEST. -/
abbrev sparesEmergencySession : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is hasEmergency ∧ x.concerns [comesToSend networkRequestName]
  demands x := x.done = false
  respected := { facts := [(hasEmergency, true)], reason := otherNetworkReason, deed := comesToSend networkRequestName, done := false }
  broken := { facts := [(hasEmergency, true)], reason := otherNetworkReason, deed := comesToSend networkRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sparesEmergencySession.watch : Watch sparesEmergencySession where read := networkSteps toDeregister

/-- If the network requests the de-registration of a UE that has an emergency PDU session, the AMF indicates to the SMF to release all non-emergency PDU sessions. -/
abbrev releasesOthersInEmergency : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is hasEmergency ∧ x.concerns [releasesNonEmergency]
  demands x := x.done = true
  respected := { facts := [(hasEmergency, true)], reason := otherNetworkReason, deed := releasesNonEmergency, done := true }
  broken := { facts := [(hasEmergency, true)], reason := otherNetworkReason, deed := releasesNonEmergency, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesOthersInEmergency.watch : Watch releasesOthersInEmergency where read := networkSteps toDeregister

/-- When the implementation specific timer expires for a UE registered for onboarding services in SNPN, or whose subscription only allows for configuration of SNPN subscription parameters in PLMN via the user plane, the AMF locally de-registers the UE if it considers it as being in 5GMM-IDLE. -/
abbrev endsOnboardingInIdle : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = onboardingTooLong ∧ (x.is registeredForOnboarding ∨ x.is onlyForSnpnConfiguration) ∧ ¬ x.is hasEmergency ∧ ((∀ a ∈ Access.all, ¬ x.is (connected a)) ∧ ∃ a ∈ Access.all, x.isNot (connected a)) ∧ x.concerns [performs localDeregistration]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, true), (connected .gpp, false)], reason := onboardingTooLong, deed := performs localDeregistration, done := true }
  broken := { facts := [(registeredForOnboarding, true), (connected .gpp, false)], reason := onboardingTooLong, deed := performs localDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsOnboardingInIdle.watch : Watch endsOnboardingInIdle where read := networkSteps toDeregister

/-- When this timer expires and the UE is in 5GMM-CONNECTED, the AMF initiates the network-initiated de-registration procedure. -/
abbrev endsOnboardingInConnected : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = onboardingTooLong ∧ (x.is registeredForOnboarding ∨ x.is onlyForSnpnConfiguration) ∧ ¬ x.is hasEmergency ∧ (∃ a ∈ Access.all, x.is (connected a)) ∧ ¬ x.is underWay ∧ x.concerns [comesToSend networkRequestName]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, true), (connected .gpp, true)], reason := onboardingTooLong, deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(registeredForOnboarding, true), (connected .gpp, true)], reason := onboardingTooLong, deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsOnboardingInConnected.watch : Watch endsOnboardingInConnected where read := networkSteps toDeregister

/-- The AMF provides the UE with a non-3GPP de-registration timer. -/
abbrev providesTimer : Rule (Step whatever) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [providesNon3gppTimer]
  demands x := x.done = true
  respected := { facts := [], deed := providesNon3gppTimer, done := true }
  broken := { facts := [], deed := providesNon3gppTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def providesTimer.watch : Watch providesTimer where read := networkSteps whatever

/-! ## With the DEREGISTRATION REQUEST of the network -/

/-- When it sends the DEREGISTRATION REQUEST, the network starts T3522. -/
abbrev startsT3522 : Rule (Step (sendsKind networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [starts t3522]
  demands x := x.done = true
  respected := { facts := [], deed := starts t3522, done := true }
  broken := { facts := [], deed := starts t3522, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3522.watch : Watch startsT3522 where read := networkSteps (sendsKind networkRequestName)

/-- When it initiates the procedure, the AMF enters the state 5GMM-DEREGISTERED-INITIATED. -/
abbrev networkEntersInitiated : Rule (Step (sendsKind networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [enters deregisteredInitiated]
  demands x := x.done = true
  respected := { facts := [], deed := enters deregisteredInitiated, done := true }
  broken := { facts := [], deed := enters deregisteredInitiated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkEntersInitiated.watch : Watch networkEntersInitiated where read := networkSteps (sendsKind networkRequestName)

/-! ## What the DEREGISTRATION REQUEST of the network says -/

/-- The network indicates in the De-registration type whether re-registration is needed or not. -/
abbrev indicatesReregistration : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is reregistrationNeeded ∨ x.isNot reregistrationNeeded)
  demands x := x.reregister = true ↔ x.is reregistrationNeeded
  respected := { facts := [(reregistrationNeeded, true)], reregister := true }
  broken := { facts := [(reregistrationNeeded, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesReregistration.watch : Watch indicatesReregistration where read := requestsOfNetwork

/-- The network indicates via the access type whether the procedure is for 3GPP access, for non-3GPP access or for both. -/
abbrev networkIndicatesSomeAccess : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := True
  demands x := x.accesses ≠ []
  respected := { facts := [] }
  broken := { facts := [], accesses := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkIndicatesSomeAccess.watch : Watch networkIndicatesSomeAccess where read := requestsOfNetwork

/-- The access type is the appropriate one: it indicates each access over which the UE is to be deregistered, and no other. -/
abbrev networkIndicatesWantedAccess : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := ∀ a ∈ Access.all, x.is (wanted a) ∨ x.isNot (wanted a)
  demands x := ∀ a ∈ Access.all, a ∈ x.accesses ↔ x.is (wanted a)
  respected := { facts := [(wanted .gpp, true), (wanted .non, false)] }
  broken := { facts := [(wanted .gpp, true), (wanted .non, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkIndicatesWantedAccess.watch : Watch networkIndicatesWantedAccess where read := requestsOfNetwork

/-- The network informs the UE that it is deregistered over an access when the UE is registered over this access. -/
abbrev networkWhereRegistered : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := ∀ a ∈ x.accesses, x.is (registered a) ∨ x.isNot (registered a)
  demands x := ∀ a ∈ x.accesses, x.is (registered a)
  respected := { facts := [(registered .gpp, true)] }
  broken := { facts := [(registered .gpp, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkWhereRegistered.watch : Watch networkWhereRegistered where read := requestsOfNetwork

/-- The procedure is for both 3GPP access and non-3GPP access when the UE is registered in the same PLMN for both. -/
abbrev networkBothInSamePlmn : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is samePlmnOnBoth ∨ x.isNot samePlmnOnBoth)
  demands x := x.accesses = [.gpp, .non] → x.is samePlmnOnBoth
  respected := { facts := [(samePlmnOnBoth, true)], accesses := [.gpp, .non] }
  broken := { facts := [(samePlmnOnBoth, false)], accesses := [.gpp, .non] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkBothInSamePlmn.watch : Watch networkBothInSamePlmn where read := requestsOfNetwork

/-- The network may include a 5GMM cause IE to specify the reason for the DEREGISTRATION REQUEST. -/
abbrev mayGiveCause : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := True
  demands x := x.cause ≠ none
  respected := { facts := [], cause := some 7 }
  broken := { facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveCause.watch : Watch mayGiveCause where read := requestsOfNetwork

/-- The 5GMM cause IE is included if a 5GMM cause is provided, and only then. -/
abbrev causeIfProvided : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is causeProvided ∨ x.isNot causeProvided)
  demands x := x.has 0x58 ↔ x.is causeProvided
  respected := { facts := [(causeProvided, true)], ies := [(0x58, [7])] }
  broken := { facts := [(causeProvided, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeIfProvided.watch : Watch causeIfProvided where read := requestsOfNetwork

/-- If the de-registration is triggered due to network slice-specific authentication and authorization failure or revocation, the 5GMM cause is #62. -/
abbrev causeForNssaa : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = nssaaFailure
  demands x := x.cause = some 62
  respected := { facts := [], reason := nssaaFailure, cause := some 62 }
  broken := { facts := [], reason := nssaaFailure }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeForNssaa.watch : Watch causeForNssaa where read := requestsOfNetwork

/-- In this case, if the UE supports extended rejected NSSAI, the AMF includes the Extended rejected NSSAI IE (0x68). -/
abbrev extendedForNssaa : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = nssaaFailure ∧ x.is supportsExtendedRejectedNssai
  demands x := x.has 0x68
  respected := { facts := [(supportsExtendedRejectedNssai, true)], reason := nssaaFailure, cause := some 62, ies := [(0x68, [])] }
  broken := { facts := [(supportsExtendedRejectedNssai, true)], reason := nssaaFailure, cause := some 62 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedForNssaa.watch : Watch extendedForNssaa where read := requestsOfNetwork

/-- In this case, if the UE does not support extended rejected NSSAI, the AMF includes the Rejected NSSAI IE (0x6D). -/
abbrev rejectedForNssaa : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = nssaaFailure ∧ x.isNot supportsExtendedRejectedNssai
  demands x := x.has 0x6d
  respected := { facts := [(supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62, ies := [(0x6d, [])] }
  broken := { facts := [(supportsExtendedRejectedNssai, false)], reason := nssaaFailure, cause := some 62 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectedForNssaa.watch : Watch rejectedForNssaa where read := requestsOfNetwork

/-- If the Extended rejected NSSAI IE is included and mapped S-NSSAIs are required as 4.6.1 says, the AMF provides mapped S-NSSAIs for the rejected NSSAI. An S-NSSAI rejected for failed or revoked slice-specific authentication (cause value 2) is one of the HPLMN already, and 9.11.3.75 leaves no place for a mapped one. -/
abbrev providesMapped : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.has 0x68 ∧ x.is mappedRequired
  demands x := ∀ s ∈ x.extended, s.why ≠ 2 → s.mapped = true
  respected := { facts := [(mappedRequired, true)], ies := [(0x68, [])], extended := [{ slice := [1], mapped := true, why := 3, backOff := none }] }
  broken := { facts := [(mappedRequired, true)], ies := [(0x68, [])], extended := [{ slice := [1], mapped := false, why := 3, backOff := none }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def providesMapped.watch : Watch providesMapped where read := requestsOfNetwork

/-- If the UE supports extended rejected NSSAI and the de-registration is triggered due to mobility management based network slice admission control, the 5GMM cause is #62. -/
abbrev causeForAdmission : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = sliceAdmission ∧ x.is supportsExtendedRejectedNssai
  demands x := x.cause = some 62
  respected := { facts := [(supportsExtendedRejectedNssai, true)], reason := sliceAdmission, cause := some 62 }
  broken := { facts := [(supportsExtendedRejectedNssai, true)], reason := sliceAdmission }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeForAdmission.watch : Watch causeForAdmission where read := requestsOfNetwork

/-- In this case, the network may include a back-off timer value for each S-NSSAI rejected with "maximum number of UEs reached" (3) in the Extended rejected NSSAI IE. -/
abbrev mayGiveBackOff : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.reason = sliceAdmission ∧ x.is supportsExtendedRejectedNssai ∧ ∃ s ∈ x.extended, s.why = 3
  demands x := ∃ s ∈ x.extended, s.why = 3 ∧ s.backOff ≠ none
  respected := { facts := [(supportsExtendedRejectedNssai, true)], reason := sliceAdmission, cause := some 62, extended := [{ slice := [1], mapped := false, why := 3, backOff := some 5 }] }
  broken := { facts := [(supportsExtendedRejectedNssai, true)], reason := sliceAdmission, cause := some 62, extended := [{ slice := [1], mapped := false, why := 3, backOff := none }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveBackOff.watch : Watch mayGiveBackOff where read := requestsOfNetwork

/-- If the de-registration is triggered for a UE supporting CAG due to CAG restrictions, the 5GMM cause is #76. -/
abbrev causeForCag : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = cagRestrictions ∧ x.is supportsCag
  demands x := x.cause = some 76
  respected := { facts := [(supportsCag, true)], reason := cagRestrictions, cause := some 76 }
  broken := { facts := [(supportsCag, true)], reason := cagRestrictions }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeForCag.watch : Watch causeForCag where read := requestsOfNetwork

/-- In this case, the network should include the "CAG information list" in the CAG information list IE (0x75) or the Extended CAG information list IE (0x71). -/
abbrev givesCagList : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.reason = cagRestrictions ∧ x.is supportsCag
  demands x := x.has 0x75 ∨ x.has 0x71
  respected := { facts := [(supportsCag, true)], reason := cagRestrictions, cause := some 76, ies := [(0x75, [])] }
  broken := { facts := [(supportsCag, true)], reason := cagRestrictions, cause := some 76 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesCagList.watch : Watch givesCagList where read := requestsOfNetwork

/-- If the de-registration is triggered for a UE not supporting CAG due to CAG restrictions, the network includes a 5GMM cause other than #76. -/
abbrev otherCauseWithoutCag : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩, ⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = cagRestrictions ∧ x.isNot supportsCag
  demands x := x.cause ≠ none ∧ x.cause ≠ some 76
  respected := { facts := [(supportsCag, false)], reason := cagRestrictions, cause := some 7 }
  broken := { facts := [(supportsCag, false)], reason := cagRestrictions, cause := some 76 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherCauseWithoutCag.watch : Watch otherCauseWithoutCag where read := requestsOfNetwork

/-- If the de-registration is triggered because the UE is in a location where the network is not allowed to operate, for a PLMN via satellite NG-RAN access or, if the UE has indicated NonSATLSP supported, via an NG-RAN access where the PLMN supports selected features of the satellite access, the 5GMM cause is #78. -/
abbrev causeForLocation : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = locationNotAllowed ∧ (x.is satelliteAccess ∨ x.is satelliteFeatures ∧ x.is nonSatLspSupported)
  demands x := x.cause = some 78
  respected := { facts := [(satelliteAccess, true)], reason := locationNotAllowed, cause := some 78 }
  broken := { facts := [(satelliteAccess, true)], reason := locationNotAllowed }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeForLocation.watch : Watch causeForLocation where read := requestsOfNetwork

/-- If the UE supports access technology utilization control and the AMF needs to update this information, it sends the DEREGISTRATION REQUEST over 3GPP access, with 5GMM cause #15 and the Access technology utilization control IE (0x63), in which it indicates NG-RAN, the access technology of the cell, as restricted (octet 4, bit 4). -/
abbrev updatesUtilization : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = utilizationUpdate ∧ x.is supportsUtilizationControl ∧ ¬ x.is satelliteAccess
  demands x := x.way = .gpp ∧ x.cause = some 15 ∧ ∃ v ∈ x.ies.lookup 0x63, octetAt v 1 / 8 % 2 = 1
  respected := { facts := [(supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 8])] }
  broken := { facts := [(supportsUtilizationControl, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesUtilization.watch : Watch updatesUtilization where read := requestsOfNetwork

/-- The same via satellite NG-RAN: the access technology of the cell, indicated as restricted, is then satellite NG-RAN (octet 4, bit 6). -/
abbrev updatesUtilizationBySatellite : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = utilizationUpdate ∧ x.is supportsUtilizationControl ∧ x.is satelliteAccess
  demands x := x.way = .gpp ∧ x.cause = some 15 ∧ ∃ v ∈ x.ies.lookup 0x63, octetAt v 1 / 32 % 2 = 1
  respected := { facts := [(supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 32])] }
  broken := { facts := [(supportsUtilizationControl, true), (satelliteAccess, true)], reason := utilizationUpdate, cause := some 15, ies := [(0x63, [0, 8])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesUtilizationBySatellite.watch : Watch updatesUtilizationBySatellite where read := requestsOfNetwork

/-- If the de-registration is triggered due to an unsuccessful outcome of an ongoing UUAA-MM procedure, to a UUAA revocation for a UE supporting UAS services that requests them, or to a change of the aerial UE subscription information, the 5GMM cause is #79. -/
abbrev causeForUas : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason ∈ [uuaaFailure, aerialSubscription] ∨ x.reason = uuaaRevocation ∧ x.is supportsUas ∧ x.is requestsUas
  demands x := x.cause = some 79
  respected := { facts := [], reason := uuaaFailure, cause := some 79 }
  broken := { facts := [], reason := uuaaFailure }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeForUas.watch : Watch causeForUas where read := requestsOfNetwork

/-- If the de-registration is triggered for a UE supporting MINT because a disaster condition no longer applies where it is, and the PLMN of the AMF is a forbidden PLMN of the UE, the 5GMM cause is #11. -/
abbrev causeForDisasterForbidden : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = disasterOver ∧ x.is supportsMint ∧ x.is forbiddenPlmn
  demands x := x.cause = some 11
  respected := { facts := [(supportsMint, true), (forbiddenPlmn, true)], reason := disasterOver, cause := some 11 }
  broken := { facts := [(supportsMint, true), (forbiddenPlmn, true)], reason := disasterOver }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeForDisasterForbidden.watch : Watch causeForDisasterForbidden where read := requestsOfNetwork

/-- If the de-registration is triggered for a UE supporting MINT because a disaster condition no longer applies where it is, and the PLMN of the AMF is an allowable PLMN of the UE, the 5GMM cause is #13. -/
abbrev causeForDisasterAllowable : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = disasterOver ∧ x.is supportsMint ∧ x.isNot forbiddenPlmn
  demands x := x.cause = some 13
  respected := { facts := [(supportsMint, true), (forbiddenPlmn, false)], reason := disasterOver, cause := some 13 }
  broken := { facts := [(supportsMint, true), (forbiddenPlmn, false)], reason := disasterOver }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeForDisasterAllowable.watch : Watch causeForDisasterAllowable where read := requestsOfNetwork

/-- In both cases, the network may include a disaster return wait range (0x2C). -/
abbrev mayGiveWaitRange : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.reason = disasterOver ∧ x.is supportsMint
  demands x := x.has 0x2c
  respected := { facts := [(supportsMint, true)], reason := disasterOver, ies := [(0x2c, [1, 2])] }
  broken := { facts := [(supportsMint, true)], reason := disasterOver }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveWaitRange.watch : Watch mayGiveWaitRange where read := requestsOfNetwork

/-- If the de-registration is triggered because all the TAIs received from the satellite NG-RAN are forbidden for roaming or for regional provision of service, the AMF includes the TAIs in the IE for the list for roaming (0x1D), in the IE for the list for regional provision of service (0x1E), or in both. -/
abbrev listsForbiddenTais : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = satelliteTaisForbidden
  demands x := x.has 0x1d ∨ x.has 0x1e
  respected := { facts := [], reason := satelliteTaisForbidden, ies := [(0x1d, [])] }
  broken := { facts := [], reason := satelliteTaisForbidden }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsForbiddenTais.watch : Watch listsForbiddenTais where read := requestsOfNetwork

/-- If the de-registration is triggered because a UE operating as an IAB-node is not authorized for IAB-node operation, the 5GMM cause is #36. -/
abbrev causeForIab : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = iabNotAuthorized
  demands x := x.cause = some 36
  respected := { facts := [], reason := iabNotAuthorized, cause := some 36 }
  broken := { facts := [], reason := iabNotAuthorized }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeForIab.watch : Watch causeForIab where read := requestsOfNetwork

/-- If the de-registration is triggered because the UE is no longer allowed to operate as MBSR and it is allowed to operate as a UE, the network indicates "re-registration required". -/
abbrev mbsrStaysAsUe : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = mbsrNoLonger ∧ x.is allowedAsUe
  demands x := x.reregister = true
  respected := { facts := [(allowedAsUe, true)], reason := mbsrNoLonger, reregister := true }
  broken := { facts := [(allowedAsUe, true)], reason := mbsrNoLonger, reregister := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsrStaysAsUe.watch : Watch mbsrStaysAsUe where read := requestsOfNetwork

/-- If the de-registration is triggered because the UE is no longer allowed to operate as MBSR and it is not allowed to operate as a UE, the network indicates "re-registration not required". -/
abbrev mbsrLeaves : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = mbsrNoLonger ∧ x.isNot allowedAsUe
  demands x := x.reregister = false
  respected := { facts := [(allowedAsUe, false)], reason := mbsrNoLonger, reregister := false }
  broken := { facts := [(allowedAsUe, false)], reason := mbsrNoLonger, reregister := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsrLeaves.watch : Watch mbsrLeaves where read := requestsOfNetwork

/-- If the de-registration is triggered because the UE becomes allowed to operate as MBSR, the network indicates "re-registration required". -/
abbrev mbsrReturns : Rule SentByNetwork where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.reason = mbsrNow
  demands x := x.reregister = true
  respected := { facts := [], reason := mbsrNow, reregister := true }
  broken := { facts := [], reason := mbsrNow, reregister := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsrReturns.watch : Watch mbsrReturns where read := requestsOfNetwork

/-! ## Optional IEs -/

/-- The AMF may include the T3346 value IE (0x5F) when general NAS level mobility management congestion control is active. -/
abbrev mayGiveT3346 : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.3"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is congestionControl
  demands x := x.has 0x5f
  respected := { facts := [(congestionControl, true)], ies := [(0x5f, [])] }
  broken := { facts := [(congestionControl, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveT3346.watch : Watch mayGiveT3346 where read := requestsOfNetwork

/-- The T3346 value IE is included only when general NAS level mobility management congestion control is active. -/
abbrev onlyGiveT3346 : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is congestionControl ∨ x.isNot congestionControl)
  demands x := x.has 0x5f → x.is congestionControl
  respected := { facts := [(congestionControl, true)], ies := [(0x5f, [])] }
  broken := { facts := [(congestionControl, false)], ies := [(0x5f, [])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyGiveT3346.watch : Watch onlyGiveT3346 where read := requestsOfNetwork

/-- The AMF may include the Rejected NSSAI IE (0x6D) to inform the UE of one or more S-NSSAIs that were rejected. -/
abbrev mayGiveRejected : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.4"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is rejectsSlices
  demands x := x.has 0x6d
  respected := { facts := [(rejectsSlices, true)], ies := [(0x6d, [])] }
  broken := { facts := [(rejectsSlices, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveRejected.watch : Watch mayGiveRejected where read := requestsOfNetwork

/-- The CAG information list IE (0x75) may be included to assign a new "CAG information list" to the UE, or to delete it. -/
abbrev mayGiveCagList : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.5"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is hasNewCagList
  demands x := x.has 0x75
  respected := { facts := [(hasNewCagList, true)], ies := [(0x75, [])] }
  broken := { facts := [(hasNewCagList, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveCagList.watch : Watch mayGiveCagList where read := requestsOfNetwork

/-- If the UE supports extended rejected NSSAI, the AMF may include the Extended rejected NSSAI IE (0x68) to inform the UE of one or more S-NSSAIs that were rejected. -/
abbrev mayGiveExtendedRejected : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.6"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is supportsExtendedRejectedNssai ∧ x.is rejectsSlices
  demands x := x.has 0x68
  respected := { facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)], ies := [(0x68, [])] }
  broken := { facts := [(supportsExtendedRejectedNssai, true), (rejectsSlices, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveExtendedRejected.watch : Watch mayGiveExtendedRejected where read := requestsOfNetwork

/-- The Extended rejected NSSAI IE is included only if the UE supports extended rejected NSSAI. -/
abbrev onlyGiveExtendedRejected : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is supportsExtendedRejectedNssai ∨ x.isNot supportsExtendedRejectedNssai)
  demands x := x.has 0x68 → x.is supportsExtendedRejectedNssai
  respected := { facts := [(supportsExtendedRejectedNssai, true)], ies := [(0x68, [])] }
  broken := { facts := [(supportsExtendedRejectedNssai, false)], ies := [(0x68, [])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyGiveExtendedRejected.watch : Watch onlyGiveExtendedRejected where read := requestsOfNetwork

/-- The Disaster return wait range IE (0x2C) may be included to assign a new disaster return wait range to the UE. -/
abbrev mayAssignWaitRange : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.7"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is hasNewWaitRange
  demands x := x.has 0x2c
  respected := { facts := [(hasNewWaitRange, true)], ies := [(0x2c, [])] }
  broken := { facts := [(hasNewWaitRange, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAssignWaitRange.watch : Watch mayAssignWaitRange where read := requestsOfNetwork

/-- If the UE supports extended CAG information list, the network may include the Extended CAG information list IE (0x71) to assign a new "CAG information list" to the UE, or to delete it. -/
abbrev mayGiveExtendedCagList : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.7A"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is supportsExtendedCagList ∧ x.is hasNewCagList
  demands x := x.has 0x71
  respected := { facts := [(supportsExtendedCagList, true), (hasNewCagList, true)], ies := [(0x71, [])] }
  broken := { facts := [(supportsExtendedCagList, true), (hasNewCagList, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveExtendedCagList.watch : Watch mayGiveExtendedCagList where read := requestsOfNetwork

/-- The Extended CAG information list IE is included only if the UE supports extended CAG information list. -/
abbrev onlyGiveExtendedCagList : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.7A"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is supportsExtendedCagList ∨ x.isNot supportsExtendedCagList)
  demands x := x.has 0x71 → x.is supportsExtendedCagList
  respected := { facts := [(supportsExtendedCagList, true)], ies := [(0x71, [])] }
  broken := { facts := [(supportsExtendedCagList, false)], ies := [(0x71, [])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyGiveExtendedCagList.watch : Watch onlyGiveExtendedCagList where read := requestsOfNetwork

/-- The AMF may include the Lower bound timer value IE (0x3A) when the 5GMM cause is set to #78. -/
abbrev mayGiveLowerBound : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.cause = some 78 ∧ x.reason ∈ ["", locationNotAllowed, otherNetworkReason]
  demands x := x.has 0x3a
  respected := { facts := [], cause := some 78, ies := [(0x3a, [33])] }
  broken := { facts := [], cause := some 78 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveLowerBound.watch : Watch mayGiveLowerBound where read := requestsOfNetwork

/-- The Lower bound timer value IE is included only when the 5GMM cause is set to #78. -/
abbrev onlyGiveLowerBound : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := True
  demands x := x.has 0x3a → x.cause = some 78
  respected := { facts := [], cause := some 78, ies := [(0x3a, [33])] }
  broken := { facts := [], cause := some 11, ies := [(0x3a, [33])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyGiveLowerBound.watch : Watch onlyGiveLowerBound where read := requestsOfNetwork

/-- The Forbidden TAI(s) for the list of "5GS forbidden tracking areas for roaming" IE (0x1D) is included only if the message is sent via satellite NG-RAN access. -/
abbrev roamingTaisViaSatellite : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.9"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is satelliteAccess ∨ x.isNot satelliteAccess)
  demands x := x.has 0x1d → x.is satelliteAccess
  respected := { facts := [(satelliteAccess, true)], ies := [(0x1d, [])] }
  broken := { facts := [(satelliteAccess, false)], ies := [(0x1d, [])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roamingTaisViaSatellite.watch : Watch roamingTaisViaSatellite where read := requestsOfNetwork

/-- The Forbidden TAI(s) for the list of "5GS forbidden tracking areas for regional provision of service" IE (0x1E) is included only if the message is sent via satellite NG-RAN access. -/
abbrev regionalTaisViaSatellite : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.10"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is satelliteAccess ∨ x.isNot satelliteAccess)
  demands x := x.has 0x1e → x.is satelliteAccess
  respected := { facts := [(satelliteAccess, true)], ies := [(0x1e, [])] }
  broken := { facts := [(satelliteAccess, false)], ies := [(0x1e, [])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def regionalTaisViaSatellite.watch : Watch regionalTaisViaSatellite where read := requestsOfNetwork

/-- The Access technology utilization control IE is included to indicate the restricted access technologies: it indicates at least one (octet 4, bits 1 to 6). -/
abbrev utilizationRestricts : Rule SentByNetwork where
  sources := [⟨"24.501", "8.2.14.11"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.has 0x63
  demands x := ∃ v ∈ x.ies.lookup 0x63, octetAt v 1 % 64 ≠ 0
  respected := { facts := [], ies := [(0x63, [0, 8])] }
  broken := { facts := [], ies := [(0x63, [0, 0])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def utilizationRestricts.watch : Watch utilizationRestricts where read := requestsOfNetwork

end FiveG.Nas
