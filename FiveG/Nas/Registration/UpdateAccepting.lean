import FiveG.Nas.Registration.UpdateVocabulary

/-! The acceptance of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.4) -/
namespace FiveG.Nas

def stopsPagingTimersCases : List StepCase :=
  [([forUpdate, t3513ForNon3gpp, allowedStatusCame], [], [stopsT3513Now]),
   ([forUpdate, runsT3565], [], [stopsT3565Now])]

/-- On the REGISTRATION REQUEST, the AMF stops T3565 if it runs, and T3513 if it runs after a paging for non-3GPP access and the request has the Allowed PDU session status IE. -/
abbrev stopsPagingTimers : Rule (Step amfGetsUpdate) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase stopsPagingTimersCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (t3513ForNon3gpp, true), (allowedStatusCame, true)], deed := stopsT3513Now, done := true }
  broken := { facts := [(forUpdate, true), (t3513ForNon3gpp, true), (allowedStatusCame, true)], deed := stopsT3513Now, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsPagingTimers.watch : Watch stopsPagingTimers where read := fun es => onlyAbout (stopsPagingTimersCases.flatMap (·.2.2)) (networkSteps amfGetsUpdate .whole es)

def renewsGutiInMobilityCases : List StepCase :=
  [([forUpdate], [onlyPeriodic, gutiAlreadyRenewed], [givesNewGuti])]

/-- The 5G-GUTI is reallocated within a mobility registration update: unless a configuration update gave a new one meanwhile, the AMF puts the new 5G-GUTI in the REGISTRATION ACCEPT. -/
abbrev renewsGutiInMobility : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase renewsGutiInMobilityCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (onlyPeriodic, false), (gutiAlreadyRenewed, false)], deed := givesNewGuti, done := true }
  broken := { facts := [(forUpdate, true), (onlyPeriodic, false), (gutiAlreadyRenewed, false)], deed := givesNewGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def renewsGutiInMobility.watch : Watch renewsGutiInMobility where read := fun es => onlyAbout (renewsGutiInMobilityCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def shouldRenewGutiPeriodicCases : List StepCase :=
  [([forUpdate, onlyPeriodic], [gutiAlreadyRenewed], [givesNewGuti])]

/-- Within a periodic registration update, the 5G-GUTI should be reallocated, with the new one in the REGISTRATION ACCEPT unless a configuration update gave it meanwhile. -/
abbrev shouldRenewGutiPeriodic : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldRenewGutiPeriodicCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (onlyPeriodic, true), (gutiAlreadyRenewed, false)], deed := givesNewGuti, done := true }
  broken := { facts := [(forUpdate, true), (onlyPeriodic, true), (gutiAlreadyRenewed, false)], deed := givesNewGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldRenewGutiPeriodic.watch : Watch shouldRenewGutiPeriodic where read := fun es => onlyAbout (shouldRenewGutiPeriodicCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def mayGiveNewTaiListCases : List StepCase :=
  [([forUpdate], [wholePlmnArea], [givesNewTaiList])]

/-- The AMF may give a new TAI list in the REGISTRATION ACCEPT of an update. -/
abbrev mayGiveNewTaiList : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveNewTaiListCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (wholePlmnArea, false)], deed := givesNewTaiList, done := true }
  broken := { facts := [(forUpdate, true), (wholePlmnArea, false)], deed := givesNewTaiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveNewTaiList.watch : Watch mayGiveNewTaiList where read := fun es => onlyAbout (mayGiveNewTaiListCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def namesServingSnpnCases : List StepCase :=
  [([forUpdate, servingSnpnChanged], [], [givesServingNidUp])]

/-- If the UE set the ESI bit and the serving SNPN changes, the AMF gives the NID of the serving SNPN. -/
abbrev namesServingSnpn : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase namesServingSnpnCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (servingSnpnChanged, true)], deed := givesServingNidUp, done := true }
  broken := { facts := [(forUpdate, true), (servingSnpnChanged, true)], deed := givesServingNidUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namesServingSnpn.watch : Watch namesServingSnpn where read := fun es => onlyAbout (namesServingSnpnCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def disablesMicoWithoutAskCases : List StepCase :=
  [([forUpdate, micoWasEnabled], [micoCame], [disablesMicoHere])]

/-- If the REGISTRATION REQUEST of an update has no MICO indication, the AMF disables MICO mode if it was enabled. -/
abbrev disablesMicoWithoutAsk : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase disablesMicoWithoutAskCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (micoWasEnabled, true), (micoCame, false)], deed := disablesMicoHere, done := true }
  broken := { facts := [(forUpdate, true), (micoWasEnabled, true), (micoCame, false)], deed := disablesMicoHere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disablesMicoWithoutAsk.watch : Watch disablesMicoWithoutAsk where read := fun es => onlyAbout (disablesMicoWithoutAskCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def liftsCongestionBackOffCases : List StepCase :=
  [([forUpdate, liftsCiotCongestion], [], [deletesBackOff])]

/-- Deciding to deactivate the congestion control for user data over the control plane, the AMF deletes the stored back-off time of the UE. -/
abbrev liftsCongestionBackOff : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase liftsCongestionBackOffCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (liftsCiotCongestion, true)], deed := deletesBackOff, done := true }
  broken := { facts := [(forUpdate, true), (liftsCiotCongestion, true)], deed := deletesBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def liftsCongestionBackOff.watch : Watch liftsCongestionBackOff where read := fun es => onlyAbout (liftsCongestionBackOffCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def noT3448WhenLiftedCases : List StepCase :=
  [([forUpdate, liftsCiotCongestion], [], [givesT3448Value])]

/-- It then gives no T3448 value. -/
abbrev noT3448WhenLifted : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noT3448WhenLiftedCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (liftsCiotCongestion, true)], deed := givesT3448Value, done := false }
  broken := { facts := [(forUpdate, true), (liftsCiotCongestion, true)], deed := givesT3448Value, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noT3448WhenLifted.watch : Watch noT3448WhenLifted where read := fun es => onlyAbout (noT3448WhenLiftedCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def ignoresInGapInUpdateCases : List StepCase :=
  [([forUpdate, gapRunsWithRequest], [gapException], [ignoresGapRequest])]

/-- While T3447 runs, the AMF ignores the Uplink data status IE and the Follow-on request pending of an update, except for an emergency PDU session in the Uplink data status IE, a UE configured for high priority access in the selected PLMN, a request as a paging response, or a UE that establishes an emergency PDU session or performs emergency services fallback. -/
abbrev ignoresInGapInUpdate : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ignoresInGapInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (gapRunsWithRequest, true), (gapException, false)], deed := ignoresGapRequest, done := true }
  broken := { facts := [(forUpdate, true), (gapRunsWithRequest, true), (gapException, false)], deed := ignoresGapRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresInGapInUpdate.watch : Watch ignoresInGapInUpdate where read := fun es => onlyAbout (ignoresInGapInUpdateCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def heedsInGapInUpdateCases : List StepCase :=
  [([forUpdate, gapRunsWithRequest, gapException], [], [ignoresGapRequest])]

/-- In these exceptions, the AMF does not ignore them. -/
abbrev heedsInGapInUpdate : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase heedsInGapInUpdateCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (gapRunsWithRequest, true), (gapException, true)], deed := ignoresGapRequest, done := false }
  broken := { facts := [(forUpdate, true), (gapRunsWithRequest, true), (gapException, true)], deed := ignoresGapRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heedsInGapInUpdate.watch : Watch heedsInGapInUpdate where read := fun es => onlyAbout (heedsInGapInUpdateCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def checksAfterIdleChangeCases : List StepCase :=
  [([forUpdate, fromS1Idle, ngksiProtects, contextFound], [], [checksWithCurrent]),
   ([forUpdate, fromS1Idle, ngksiProtects], [contextFound], [treatsAsCheckFailed])]

/-- After an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode, for a request protected with the current 5G NAS security context that its ngKSI names, an AMF that retrieves this context checks the request and protects the REGISTRATION ACCEPT with it; one that cannot treats the request as failing the integrity check. -/
abbrev checksAfterIdleChange : Rule (Step amfGetsUpdate) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase checksAfterIdleChangeCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (fromS1Idle, true), (ngksiProtects, true), (contextFound, true)], deed := checksWithCurrent, done := true }
  broken := { facts := [(forUpdate, true), (fromS1Idle, true), (ngksiProtects, true), (contextFound, true)], deed := checksWithCurrent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksAfterIdleChange.watch : Watch checksAfterIdleChange where read := fun es => onlyAbout (checksAfterIdleChangeCases.flatMap (·.2.2)) (networkSteps amfGetsUpdate .whole es)

def mayFailWithoutAdditionalCases : List StepCase :=
  [([forUpdate, fromS1Idle, ngksiProtects], [registrationRequestHad "an additional GUTI"], [treatsAsCheckFailed])]

/-- If the UE gave no Additional GUTI IE, the AMF may treat the request so too. -/
abbrev mayFailWithoutAdditional : Rule (Step amfGetsUpdate) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayFailWithoutAdditionalCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (fromS1Idle, true), (ngksiProtects, true), (registrationRequestHad "an additional GUTI", false)], deed := treatsAsCheckFailed, done := true }
  broken := { facts := [(forUpdate, true), (fromS1Idle, true), (ngksiProtects, true), (registrationRequestHad "an additional GUTI", false)], deed := treatsAsCheckFailed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayFailWithoutAdditional.watch : Watch mayFailWithoutAdditional where read := fun es => onlyAbout (mayFailWithoutAdditionalCases.flatMap (·.2.2)) (networkSteps amfGetsUpdate .whole es)

def checksAfterConnectedChangeCases : List StepCase :=
  [([forUpdate, changeInConnected], [], [checksWithKamfPrime]),
   ([forUpdate, changeInConnected], [validNonCurrentKsi], [removesNonCurrent, usesMappedContext]),
   ([forUpdate, changeInConnected, validNonCurrentKsi, choosesNative], [], [startsSmcForNative]),
   ([forUpdate, changeInConnected, validNonCurrentKsi], [choosesNative], [usesMappedContext])]

/-- After a change from S1 mode to N1 mode in 5GMM-CONNECTED mode, the AMF checks the request with the derived K'AMF and verifies the security capabilities; without a valid KSIAMF in the Non-current native NAS key set identifier IE, it removes the non-current native contexts and uses the mapped context; with one, it starts a security mode control procedure for the native context if it decides to use it, or uses the mapped context. -/
abbrev checksAfterConnectedChange : Rule (Step amfGetsUpdate) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase checksAfterConnectedChangeCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (changeInConnected, true)], deed := checksWithKamfPrime, done := true }
  broken := { facts := [(forUpdate, true), (changeInConnected, true)], deed := checksWithKamfPrime, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksAfterConnectedChange.watch : Watch checksAfterConnectedChange where read := fun es => onlyAbout (checksAfterConnectedChangeCases.flatMap (·.2.2)) (networkSteps amfGetsUpdate .whole es)

def smsInUpdateCases : List StepCase :=
  [([forUpdate, registrationRequestHad "SMS over NAS supported", smsfAddressKept, smsDeliverable, allowsSmsNas], [], [saysSmsAllowed]),
   ([forUpdate, registrationRequestHad "SMS over NAS supported", smsfAddressKept, smsfActivated, allowsSmsNas], [smsDeliverable], [saysSmsAllowed, storesSmsValue]),
   ([forUpdate, registrationRequestHad "SMS over NAS supported", smsfSelected, smsfActivated, allowsSmsNas], [smsfAddressKept], [saysSmsAllowed, storesSmsfAddress, storesSmsValue])]

/-- If the UE asks for SMS over NAS and the AMF allows it, the AMF says that SMS over NAS is allowed when it holds an SMSF address and the UE is available for SMS, or the SMSF confirmed the activation for a stored address, or for a newly selected SMSF; it then stores the address if it had none, stores the value given and considers the UE available for SMS. -/
abbrev smsInUpdate : Rule (Step settlesSmsHere) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase smsInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (registrationRequestHad "SMS over NAS supported", true), (smsfAddressKept, true), (smsDeliverable, true), (allowsSmsNas, true)], deed := saysSmsAllowed, done := true }
  broken := { facts := [(forUpdate, true), (registrationRequestHad "SMS over NAS supported", true), (smsfAddressKept, true), (smsDeliverable, true), (allowsSmsNas, true)], deed := saysSmsAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smsInUpdate.watch : Watch smsInUpdate where read := fun es => onlyAbout (smsInUpdateCases.flatMap (·.2.2)) (networkSteps settlesSmsHere .whole es)

def smsRefusedInUpdateCases : List StepCase :=
  [([forUpdate, registrationRequestHad "SMS over NAS supported"], [smsfAddressKept, smsfSelected], [saysSmsNotAllowed]),
   ([forUpdate, registrationRequestHad "SMS over NAS supported"], [smsDeliverable, smsfActivated], [saysSmsNotAllowed]),
   ([forUpdate], [allowsSmsNas], [saysSmsNotAllowed]),
   ([forUpdate], [registrationRequestHad "SMS over NAS supported"], [marksSmsUnavailable])]

/-- The AMF says that SMS over NAS is not allowed if the SMSF selection or activation that the update needed failed, or if it does not allow SMS over NAS; if the UE does not ask for SMS over NAS, it marks it unavailable for it. -/
abbrev smsRefusedInUpdate : Rule (Step settlesSmsHere) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase smsRefusedInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (registrationRequestHad "SMS over NAS supported", true), (smsfAddressKept, false), (smsfSelected, false)], deed := saysSmsNotAllowed, done := true }
  broken := { facts := [(forUpdate, true), (registrationRequestHad "SMS over NAS supported", true), (smsfAddressKept, false), (smsfSelected, false)], deed := saysSmsNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smsRefusedInUpdate.watch : Watch smsRefusedInUpdate where read := fun es => onlyAbout (smsRefusedInUpdateCases.flatMap (·.2.2)) (networkSteps settlesSmsHere .whole es)

def dropsRadioCapabilityOnAskCases : List StepCase :=
  [([forUpdate, registrationRequestHad "UE radio capability update needed"], [], [dropsRadioCapability])]

/-- If the NG-RAN-RCU bit asks for a UE radio capability update, the AMF deletes the radio capability information or ID that it stores. -/
abbrev dropsRadioCapabilityOnAsk : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase dropsRadioCapabilityOnAskCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (registrationRequestHad "UE radio capability update needed", true)], deed := dropsRadioCapability, done := true }
  broken := { facts := [(forUpdate, true), (registrationRequestHad "UE radio capability update needed", true)], deed := dropsRadioCapability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsRadioCapabilityOnAsk.watch : Watch dropsRadioCapabilityOnAsk where read := fun es => onlyAbout (dropsRadioCapabilityOnAskCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def dropsUnaskedSessionsCases : List StepCase :=
  [([forUpdate, sessionSliceNotAsked], [onboardingSessionUp], [releasesUnaskedSessionsUp])]

/-- The AMF releases locally, and asks the SMF to release locally, the PDU sessions whose S-NSSAI is not in the requested NSSAI, but those of the onboarding configuration data. -/
abbrev dropsUnaskedSessions : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase dropsUnaskedSessionsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (sessionSliceNotAsked, true), (onboardingSessionUp, false)], deed := releasesUnaskedSessionsUp, done := true }
  broken := { facts := [(forUpdate, true), (sessionSliceNotAsked, true), (onboardingSessionUp, false)], deed := releasesUnaskedSessionsUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsUnaskedSessions.watch : Watch dropsUnaskedSessions where read := fun es => onlyAbout (dropsUnaskedSessionsCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def mapsConfiguredSlicesCases : List StepCase :=
  [([forUpdate, acceptHas "a new configured NSSAI", mappedRequiredUp], [], [givesMappedConfiguredUp])]

/-- With a new configured NSSAI, the AMF gives its mapped S-NSSAIs when 4.6.1 requires them. -/
abbrev mapsConfiguredSlices : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase mapsConfiguredSlicesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptHas "a new configured NSSAI", true), (mappedRequiredUp, true)], deed := givesMappedConfiguredUp, done := true }
  broken := { facts := [(forUpdate, true), (acceptHas "a new configured NSSAI", true), (mappedRequiredUp, true)], deed := givesMappedConfiguredUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mapsConfiguredSlices.watch : Watch mapsConfiguredSlices where read := fun es => onlyAbout (mapsConfiguredSlicesCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def mayRenewAllowedCases : List StepCase :=
  [([forUpdate, onlyPeriodic], [registeredForOnboarding], [givesNewAllowed, givesAllowedAndPending]),
   ([forUpdate, nbN1], [registeredForOnboarding], [givesNewAllowed, givesAllowedAndPending])]

/-- In a periodic registration update, or a mobility one in NB-N1 mode, outside onboarding, the AMF may give a new allowed NSSAI, a new partially allowed NSSAI or both, or both a new allowed and a pending NSSAI. -/
abbrev mayRenewAllowed : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayRenewAllowedCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (onlyPeriodic, true), (registeredForOnboarding, false)], deed := givesNewAllowed, done := true }
  broken := { facts := [(forUpdate, true), (onlyPeriodic, true), (registeredForOnboarding, false)], deed := givesNewAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRenewAllowed.watch : Watch mayRenewAllowed where read := fun es => onlyAbout (mayRenewAllowedCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def givesPendingInUpdateCases : List StepCase :=
  [([forUpdate, onlyPeriodic, nssaaSaid, nssaaPendingHere], [registeredForOnboarding], [givesPendingNowUp]),
   ([forUpdate, nbN1, nssaaSaid, nssaaPendingHere], [registeredForOnboarding], [givesPendingNowUp]),
   ([forUpdate, onlyPeriodic, pendingWithoutAllowed], [registeredForOnboarding], [saysNssaaToComeUp]),
   ([forUpdate, nbN1, pendingWithoutAllowed], [registeredForOnboarding], [saysNssaaToComeUp])]

/-- There, for a UE that supports slice-specific authentication and authorization with some of it to come or ongoing for the current PLMN, the AMF gives a pending NSSAI; giving it without an allowed NSSAI while no S-NSSAI is allowed, it sets the NSSAA to be performed indicator. -/
abbrev givesPendingInUpdate : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesPendingInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (onlyPeriodic, true), (nssaaSaid, true), (nssaaPendingHere, true), (registeredForOnboarding, false)], deed := givesPendingNowUp, done := true }
  broken := { facts := [(forUpdate, true), (onlyPeriodic, true), (nssaaSaid, true), (nssaaPendingHere, true), (registeredForOnboarding, false)], deed := givesPendingNowUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPendingInUpdate.watch : Watch givesPendingInUpdate where read := fun es => onlyAbout (givesPendingInUpdateCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def reactivatesOnUplinkStatusCases : List StepCase :=
  [([forUpdate, uplinkStatusCame, outsideAllowedArea], [onlyEmergencyBlocked], [saysCause28]),
   ([forUpdate, uplinkStatusCame], [outsideAllowedArea], [reestablishesViaSmf, givesReactivationResult, tellsLadnPresenceUp]),
   ([forUpdate, uplinkStatusCame, onlyEmergencyBlocked], [], [reestablishesViaSmf, givesReactivationResult, tellsLadnPresenceUp])]

/-- With the Uplink data status IE, an AMF that finds the UE out of its allowed area, for non-emergency sessions or a UE without high priority access, answers that the user-plane resources cannot be re-established, with cause #28; otherwise it asks the SMF to re-establish them, gives the result and tells the SMF of a session for LADN whether the UE is in its service area. -/
abbrev reactivatesOnUplinkStatus : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase reactivatesOnUplinkStatusCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (uplinkStatusCame, true), (outsideAllowedArea, true), (onlyEmergencyBlocked, false)], deed := saysCause28, done := true }
  broken := { facts := [(forUpdate, true), (uplinkStatusCame, true), (outsideAllowedArea, true), (onlyEmergencyBlocked, false)], deed := saysCause28, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reactivatesOnUplinkStatus.watch : Watch reactivatesOnUplinkStatus where read := fun es => onlyAbout (reactivatesOnUplinkStatusCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def mayReactivateForDCases : List StepCase :=
  [([forUpdate, sentForTriggerD], [uplinkStatusCame], [reestablishesViaSmf])]

/-- Without the Uplink data status IE, for an update sent for case d), the AMF may ask the SMF to re-establish the user-plane resources. -/
abbrev mayReactivateForD : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayReactivateForDCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (sentForTriggerD, true), (uplinkStatusCame, false)], deed := reestablishesViaSmf, done := true }
  broken := { facts := [(forUpdate, true), (sentForTriggerD, true), (uplinkStatusCame, false)], deed := reestablishesViaSmf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReactivateForD.watch : Watch mayReactivateForD where read := fun es => onlyAbout (mayReactivateForDCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def sparesSwitchedSessionsCases : List StepCase :=
  [([forUpdate, switchUnlisted], [], [keepsSwitchedSessionsUp])]

/-- For an update for non-3GPP access path switching, the AMF does not release the PDU sessions that the Uplink data status IE leaves out, and releases the user plane resources of their old non-3GPP access. -/
abbrev sparesSwitchedSessions : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sparesSwitchedSessionsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (switchUnlisted, true)], deed := keepsSwitchedSessionsUp, done := true }
  broken := { facts := [(forUpdate, true), (switchUnlisted, true)], deed := keepsSwitchedSessionsUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sparesSwitchedSessions.watch : Watch sparesSwitchedSessions where read := fun es => onlyAbout (sparesSwitchedSessionsCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def syncsSessionStatusCases : List StepCase :=
  [([forUpdate, sessionStatusCame], [], [releasesInactiveSessions]),
   ([forUpdate, needsStatusSync], [], [givesSessionStatusNow])]

/-- With a PDU session status IE, the AMF releases locally, for single access and MA PDU sessions, those that the UE says inactive or without user plane resources on this access while it does not, and gives back a PDU session status IE; it gives one too when it needs to synchronize the status. -/
abbrev syncsSessionStatus : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase syncsSessionStatusCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (sessionStatusCame, true)], deed := releasesInactiveSessions, done := true }
  broken := { facts := [(forUpdate, true), (sessionStatusCame, true)], deed := releasesInactiveSessions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def syncsSessionStatus.watch : Watch syncsSessionStatus where read := fun es => onlyAbout (syncsSessionStatusCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def answersAllowedStatusCases : List StepCase :=
  [([forUpdate, allowedStatusCame, smfSignallingOnly], [], [forwardsSignallingUp]),
   ([forUpdate, allowedStatusCame, smfDataPending], [], [tellsSmfReactivation]),
   ([forUpdate, allowedStatusCame, smfBothPending], [], [tellsSmfReactivation, discardsNon3gppMessage]),
   ([forUpdate, allowedStatusCame], [], [givesReestablished])]

/-- With the Allowed PDU session status IE, the AMF forwards via 3GPP access the 5GSM messages of an SMF with signalling only pending; tells an SMF with data pending whether the reactivation over 3GPP access can be performed, as the IE lists the session or not, and discards the 5GSM messages of non-3GPP sessions if signalling is pending too; and gives the sessions re-established. -/
abbrev answersAllowedStatus : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase answersAllowedStatusCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (allowedStatusCame, true), (smfSignallingOnly, true)], deed := forwardsSignallingUp, done := true }
  broken := { facts := [(forUpdate, true), (allowedStatusCame, true), (smfSignallingOnly, true)], deed := forwardsSignallingUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersAllowedStatus.watch : Watch answersAllowedStatus where read := fun es => onlyAbout (answersAllowedStatusCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def answersBearerStatusCases : List StepCase :=
  [([forUpdate, bearerStatusCame], [], [handlesBearerStatusUp]),
   ([forUpdate, bearerStatusMade], [], [givesBearerStatusUp])]

/-- The AMF handles an EPS bearer context status IE received as 23.502 says, and gives one with the active mapped EPS bearer contexts when the change from S1 mode generated this information and it supports N26. -/
abbrev answersBearerStatus : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase answersBearerStatusCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (bearerStatusCame, true)], deed := handlesBearerStatusUp, done := true }
  broken := { facts := [(forUpdate, true), (bearerStatusCame, true)], deed := handlesBearerStatusUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersBearerStatus.watch : Watch answersBearerStatus where read := fun es => onlyAbout (answersBearerStatusCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def explainsNoReactivationCases : List StepCase :=
  [([forUpdate, cannotReactivate], [], [saysNotReestablished]),
   ([forUpdate, cannotReactivate, smfSaysOutsideLadn], [], [givesCause43]),
   ([forUpdate, cannotReactivate, smfSaysPrioritized], [], [givesCause28]),
   ([forUpdate, cannotReactivate, smfSaysNoUpf], [], [givesCause92]),
   ([forUpdate, cannotReactivate, smfSaysNsac], [], [givesCause69])]

/-- If it cannot establish the user-plane resources of a session, the AMF says so in the PDU session reactivation result IE, with cause #43 when the SMF says the UE is out of the LADN service area, #28 when only prioritized services are allowed, #92 when the UPF lacks the resource, #69 when NSAC makes the S-NSSAI unavailable. -/
abbrev explainsNoReactivation : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase explainsNoReactivationCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (cannotReactivate, true)], deed := saysNotReestablished, done := true }
  broken := { facts := [(forUpdate, true), (cannotReactivate, true)], deed := saysNotReestablished, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def explainsNoReactivation.watch : Watch explainsNoReactivation where read := fun es => onlyAbout (explainsNoReactivationCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def mayExplainNoReactivationCases : List StepCase :=
  [([forUpdate, cannotReactivate, outsideSliceArea], [], [givesCause69]),
   ([forUpdate, cannotReactivate], [smfSaysOutsideLadn, smfSaysPrioritized, smfSaysNoUpf, smfSaysNsac, outsideSliceArea], [givesSomeCause])]

/-- Outside the NS-AoS of the S-NSSAI, it may give cause #69; for another reason, it may give an error cause. -/
abbrev mayExplainNoReactivation : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayExplainNoReactivationCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (cannotReactivate, true), (outsideSliceArea, true)], deed := givesCause69, done := true }
  broken := { facts := [(forUpdate, true), (cannotReactivate, true), (outsideSliceArea, true)], deed := givesCause69, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayExplainNoReactivation.watch : Watch mayExplainNoReactivation where read := fun es => onlyAbout (mayExplainNoReactivationCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def mayGiveLadnInUpdateCases : List StepCase :=
  [([forUpdate], [], [mayGiveLadnUpdate])]

/-- The AMF may give the LADN information, and the extended LADN information to a UE that set the LADN-DS bit, as 5.5.1.2.4 says. -/
abbrev mayGiveLadnInUpdate : Rule (Step givesLadnInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveLadnInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := mayGiveLadnUpdate, done := true }
  broken := { facts := [(forUpdate, true)], deed := mayGiveLadnUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveLadnInUpdate.watch : Watch mayGiveLadnInUpdate where read := fun es => onlyAbout (mayGiveLadnInUpdateCases.flatMap (·.2.2)) (networkSteps givesLadnInAccept .whole es)

def holdsOldResourcesCases : List StepCase :=
  [([forUpdate, pathSwitchAsked, askedToKeepOld, keepsOldResourcesUp, sessionInUplinkStatus], [], [keepsOldResourcesNow]),
   ([forUpdate, pathSwitchAsked], [askedToKeepOld], [releasesOldResources]),
   ([forUpdate, pathSwitchAsked], [keepsOldResourcesUp], [releasesOldResources]),
   ([forUpdate, pathSwitchAsked], [sessionInUplinkStatus], [releasesOldResources])]

/-- At an update for non-3GPP access path switching: if the UE asked by the NSONR bit to keep using the old non-3GPP resources and the AMF supports it, the AMF keeps the old resources of the PDU sessions that support the switching and that the Uplink data status IE lists until the new ones are established. Otherwise, without this request or this support, or for a session that is not listed, it releases the old resources before going on with the registration. -/
abbrev holdsOldResources : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase holdsOldResourcesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (pathSwitchAsked, true), (askedToKeepOld, true), (keepsOldResourcesUp, true), (sessionInUplinkStatus, true)], deed := keepsOldResourcesNow, done := true }
  broken := { facts := [(forUpdate, true), (pathSwitchAsked, true), (askedToKeepOld, true), (keepsOldResourcesUp, true), (sessionInUplinkStatus, true)], deed := keepsOldResourcesNow, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holdsOldResources.watch : Watch holdsOldResources where read := fun es => onlyAbout (holdsOldResourcesCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def mayAnswerUnknownUeCases : List StepCase :=
  [([forUpdate, identityUnknown], [], [mayActAsInitial])]

/-- If the network cannot derive the identity of the UE from its 5G-GUTI, the AMF may act as 5.5.1.2.4 says with a PDU session status IE saying all sessions inactive. -/
abbrev mayAnswerUnknownUe : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayAnswerUnknownUeCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (identityUnknown, true)], deed := mayActAsInitial, done := true }
  broken := { facts := [(forUpdate, true), (identityUnknown, true)], deed := mayActAsInitial, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAnswerUnknownUe.watch : Watch mayAnswerUnknownUe where read := fun es => onlyAbout (mayAnswerUnknownUeCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def answersEmmRegisteredCases : List StepCase :=
  [([forUpdate, identityUnknown, emmRegisteredNoN26], [], [actsAsInitialAccept])]

/-- If the UE status IE says EMM-REGISTERED and the AMF has no N26 interface, it acts as 5.5.1.2.4 says. -/
abbrev answersEmmRegistered : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase answersEmmRegisteredCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (identityUnknown, true), (emmRegisteredNoN26, true)], deed := actsAsInitialAccept, done := true }
  broken := { facts := [(forUpdate, true), (identityUnknown, true), (emmRegisteredNoN26, true)], deed := actsAsInitialAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersEmmRegistered.watch : Watch answersEmmRegistered where read := fun es => onlyAbout (answersEmmRegisteredCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def unavailabilityInUpdateCases : List StepCase :=
  [([forUpdate, unavailableForUe], [periodicType], [takesUeUnavailability, decidesEndReport, releasesAfterUpdateUp]),
   ([forUpdate, unavailableForCoverage], [periodicType], [determinesUnavailability, decidesEndReport])]

/-- For unavailability due to UE reasons, the AMF takes and stores the period given by the UE, decides whether the UE has to report its end, and releases the signalling connection right after the registration; for discontinuous coverage, it determines and stores the period from the UE or from satellite coverage information and decides on the end report. -/
abbrev unavailabilityInUpdate : Rule (Step givesAssistanceInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unavailabilityInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (unavailableForUe, true), (periodicType, false)], deed := takesUeUnavailability, done := true }
  broken := { facts := [(forUpdate, true), (unavailableForUe, true), (periodicType, false)], deed := takesUeUnavailability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unavailabilityInUpdate.watch : Watch unavailabilityInUpdate where read := fun es => onlyAbout (unavailabilityInUpdateCases.flatMap (·.2.2)) (networkSteps givesAssistanceInAccept .whole es)

def noUnavailabilityInPeriodicCases : List StepCase :=
  [([forUpdate, periodicType], [], [givesUnavailabilityConfig])]

/-- The REGISTRATION ACCEPT of a periodic registration update has no Unavailability configuration IE. -/
abbrev noUnavailabilityInPeriodic : Rule (Step givesAssistanceInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noUnavailabilityInPeriodicCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (periodicType, true)], deed := givesUnavailabilityConfig, done := false }
  broken := { facts := [(forUpdate, true), (periodicType, true)], deed := givesUnavailabilityConfig, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUnavailabilityInPeriodic.watch : Watch noUnavailabilityInPeriodic where read := fun es => onlyAbout (noUnavailabilityInPeriodicCases.flatMap (·.2.2)) (networkSteps givesAssistanceInAccept .whole es)

def mayAcceptForEmergencyCases : List StepCase :=
  [([forUpdate, restrictedButEmergency], [], [acceptsForEmergency])]

/-- If restrictions bar the TA or the CAG cell but the UE has an emergency PDU session, the AMF may accept the request and have the non-emergency sessions released. -/
abbrev mayAcceptForEmergency : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayAcceptForEmergencyCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (restrictedButEmergency, true)], deed := acceptsForEmergency, done := true }
  broken := { facts := [(forUpdate, true), (restrictedButEmergency, true)], deed := acceptsForEmergency, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAcceptForEmergency.watch : Watch mayAcceptForEmergency where read := fun es => onlyAbout (mayAcceptForEmergencyCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def keepsEmergencyInAcceptCases : List StepCase :=
  [([forUpdate, restrictedButEmergency], [], [releasesEmergencyToo])]

/-- It does not have the emergency PDU session released. -/
abbrev keepsEmergencyInAccept : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase keepsEmergencyInAcceptCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (restrictedButEmergency, true)], deed := releasesEmergencyToo, done := false }
  broken := { facts := [(forUpdate, true), (restrictedButEmergency, true)], deed := releasesEmergencyToo, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsEmergencyInAccept.watch : Watch keepsEmergencyInAccept where read := fun es => onlyAbout (keepsEmergencyInAcceptCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def marksEmergencyAfterReleaseCases : List StepCase :=
  [([forUpdate, releasedNonEmergency], [], [setsEmergencyRegistered])]

/-- Having had them released, the network behaves as if the UE were registered for emergency services and sets the emergency registered bit. -/
abbrev marksEmergencyAfterRelease : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase marksEmergencyAfterReleaseCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (releasedNonEmergency, true)], deed := setsEmergencyRegistered, done := true }
  broken := { facts := [(forUpdate, true), (releasedNonEmergency, true)], deed := setsEmergencyRegistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marksEmergencyAfterRelease.watch : Watch marksEmergencyAfterRelease where read := fun es => onlyAbout (marksEmergencyAfterReleaseCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def mayTimeOnboardingAfterMoveCases : List StepCase :=
  [([forUpdate, newAmfOnboarding], [], [mayTimeNewOnboarding])]

/-- After an AMF change, a new AMF told that the UE is registered for onboarding services in SNPN may start an onboarding timer when the update succeeds. -/
abbrev mayTimeOnboardingAfterMove : Rule (Step initialCompletedAtAmf) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayTimeOnboardingAfterMoveCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (newAmfOnboarding, true)], deed := mayTimeNewOnboarding, done := true }
  broken := { facts := [(forUpdate, true), (newAmfOnboarding, true)], deed := mayTimeNewOnboarding, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTimeOnboardingAfterMove.watch : Watch mayTimeOnboardingAfterMove where read := fun es => onlyAbout (mayTimeOnboardingAfterMoveCases.flatMap (·.2.2)) (networkSteps initialCompletedAtAmf .whole es)

end FiveG.Nas
