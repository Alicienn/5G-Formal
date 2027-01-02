import FiveG.Nas.General.Vocabulary

/-! What the NAS layer gives the lower layers about network slices (24.501 4.6.2.3, 4.6.2.6) -/
namespace FiveG.Nas

def nssaiByInclusionModeCases : List StepCase :=
  [([modeA, byInitialReg], [byEmergencyOrDereg, forOnboarding], [givesLowerRequested]),
   ([modeB, byInitialReg], [byEmergencyOrDereg, forOnboarding], [givesLowerRequested]),
   ([modeC, byInitialReg], [byEmergencyOrDereg, forOnboarding], [givesLowerRequested]),
   ([modeA, byMobilityOther], [byEmergencyOrDereg, forOnboarding], [givesLowerRequested]),
   ([modeB, byMobilityOther], [byEmergencyOrDereg, forOnboarding], [givesLowerRequested]),
   ([modeC, byMobilityOther], [byEmergencyOrDereg, forOnboarding], [givesLowerRequested]),
   ([modeA, byMobilityGn], [byEmergencyOrDereg, forOnboarding], [givesLowerAllowed]),
   ([modeB, byMobilityGn], [byEmergencyOrDereg, forOnboarding], [givesLowerAllowed]),
   ([modeA, byPeriodic], [byEmergencyOrDereg, forOnboarding], [givesLowerAllowed]),
   ([modeB, byPeriodic], [byEmergencyOrDereg, forOnboarding], [givesLowerAllowed]),
   ([modeA, byServiceRequest], [byEmergencyOrDereg, forOnboarding], [givesLowerAllowed]),
   ([modeB, byServiceRequest], [byEmergencyOrDereg, forOnboarding], [givesLowerSessionSlices]),
   ([modeNone, toNewNetwork], [via3gpp, byEmergencyOrDereg, forOnboarding], [givesLowerRequested])]

/-- By table 4.6.2.3.1: in modes A, B and C, a REGISTRATION REQUEST for initial registration, or for mobility updating other than cases g) and n), goes with the requested NSSAI; in modes A and B, one for cases g) or n) or for periodic updating goes with the allowed and partially allowed NSSAI; a SERVICE REQUEST goes with these in mode A and with the S-NSSAIs of the sessions or interaction concerned in mode B. Registering to a new network over non-3GPP access without stored mode, the UE gives the requested NSSAI. -/
abbrev nssaiByInclusionMode : Rule (Step ueSendsInitialIdle) where
  sources := [⟨"24.501", "4.6.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nssaiByInclusionModeCases
  demands x := x.done = true
  respected := { facts := [(modeA, true), (byInitialReg, true), (byEmergencyOrDereg, false), (forOnboarding, false)], deed := givesLowerRequested, done := true }
  broken := { facts := [(modeA, true), (byInitialReg, true), (byEmergencyOrDereg, false), (forOnboarding, false)], deed := givesLowerRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaiByInclusionMode.watch : Watch nssaiByInclusionMode where read := fun es => onlyAbout (nssaiByInclusionModeCases.flatMap (·.2.2)) (ueSteps ueSendsInitialIdle .whole es)

def noNssaiToLowerCases : List StepCase :=
  [([modeD], [], [givesLowerNssai]),
   ([modeC, byMobilityGn], [], [givesLowerNssai]),
   ([modeC, byPeriodic], [], [givesLowerNssai]),
   ([modeC, byServiceRequest], [], [givesLowerNssai]),
   ([byEmergencyOrDereg], [], [givesLowerNssai]),
   ([forOnboarding], [], [givesLowerNssai]),
   ([modeNone, toNewNetwork, via3gpp], [], [givesLowerNssai]),
   ([modeNone, afterS1ToN1, via3gpp], [], [givesLowerNssai]),
   ([], [], [givesLowerMappedHome])]

/-- No NSSAI goes to the lower layers in mode D, in mode C but for initial registration and mobility updating other than cases g) and n), for emergency services or de-registration, for onboarding services in SNPN, or over 3GPP access without stored mode when registering to a new network or after a change from S1 mode; mapped S-NSSAIs of the HPLMN are never part of what is given. -/
abbrev noNssaiToLower : Rule (Step ueSendsInitialIdle) where
  sources := [⟨"24.501", "4.6.2.3"⟩, ⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noNssaiToLowerCases
  demands x := x.done = false
  respected := { facts := [(modeD, true)], deed := givesLowerNssai, done := false }
  broken := { facts := [(modeD, true)], deed := givesLowerNssai, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNssaiToLower.watch : Watch noNssaiToLower where read := fun es => onlyAbout (noNssaiToLowerCases.flatMap (·.2.2)) (ueSteps ueSendsInitialIdle .whole es)

def storesInclusionModeCases : List StepCase :=
  [([acceptHasMode], [], [storesIndicatedMode, appliesModeInArea]),
   ([defaultModeC], [acceptHasMode], [storesModeC]),
   ([over3gppOrTrusted], [acceptHasMode, defaultModeC], [storesModeD]),
   ([], [acceptHasMode, defaultModeC, over3gppOrTrusted], [storesModeB])]

/-- The UE stores the mode the AMF indicates and applies it over the access in the current network and its equivalents in the registration area; without indication, it stores mode C if pre-configured so for its home network, else mode D over 3GPP or trusted non-3GPP access, and mode B over untrusted non-3GPP or wireline access. -/
abbrev storesInclusionMode : Rule (Step ueGetsInclusionMode) where
  sources := [⟨"24.501", "4.6.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesInclusionModeCases
  demands x := x.done = true
  respected := { facts := [(acceptHasMode, true)], deed := storesIndicatedMode, done := true }
  broken := { facts := [(acceptHasMode, true)], deed := storesIndicatedMode, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesInclusionMode.watch : Watch storesInclusionMode where read := fun es => onlyAbout (storesInclusionModeCases.flatMap (·.2.2)) (ueSteps ueGetsInclusionMode .whole es)

def mayIndicateInclusionModeCases : List StepCase :=
  [([], [], [indicatesInclusionMode])]

/-- The AMF may indicate an NSSAI inclusion mode in the REGISTRATION ACCEPT. -/
abbrev mayIndicateInclusionMode : Rule (Step nwAcceptsWithMode) where
  sources := [⟨"24.501", "4.6.2.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayIndicateInclusionModeCases
  demands x := x.done = true
  respected := { facts := [], deed := indicatesInclusionMode, done := true }
  broken := { facts := [], deed := indicatesInclusionMode, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIndicateInclusionMode.watch : Watch mayIndicateInclusionMode where read := fun es => onlyAbout (mayIndicateInclusionModeCases.flatMap (·.2.2)) (networkSteps nwAcceptsWithMode .whole es)

def feedsLowerSlicesCases : List StepCase :=
  [([nsagHeld], [], [givesLowerNsag]),
   ([], [], [givesLowerSlicesForReselection]),
   ([attemptIdleOrInactive, attemptByRegistration], [], [givesAttemptRequested]),
   ([attemptIdleOrInactive, attemptByService], [], [givesAttemptSessionNssai]),
   ([attemptIdleOrInactive, attemptForSession], [], [givesAttemptSessionSlice]),
   ([attemptIdleOrInactive, attemptWithoutSlice], [], [givesAttemptNoSlice]),
   ([attemptIdleOrInactive], [attemptByRegistration, attemptByService, attemptForSession, attemptWithoutSlice], [givesAttemptAllowed])]

/-- The UE NAS layer gives the lower layers its latest NSAG information, the slices for network slice-based cell reselection, and for an access attempt in 5GMM-IDLE or with RRC inactive indication the S-NSSAIs for network slice-based random access: the requested NSSAI for a registration, the slices of the sessions in the status IEs for a service request, the slice of the session for its data or 5GSM message, none for de-registration, establishment without S-NSSAI, a service request for the NAS transport of SMS, LPP, UPP-CMI, SLPP, SOR, UE policy, UE parameters update or location services contents, or emergency services, and the allowed and partially allowed NSSAI otherwise. -/
abbrev feedsLowerSlices : Rule (Step ueFeedsLowerSlices) where
  sources := [⟨"24.501", "4.6.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase feedsLowerSlicesCases
  demands x := x.done = true
  respected := { facts := [(nsagHeld, true)], deed := givesLowerNsag, done := true }
  broken := { facts := [(nsagHeld, true)], deed := givesLowerNsag, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def feedsLowerSlices.watch : Watch feedsLowerSlices where read := fun es => onlyAbout (feedsLowerSlicesCases.flatMap (·.2.2)) (ueSteps ueFeedsLowerSlices .whole es)

def nsagContentsCases : List StepCase :=
  [([], [], [nsagSlicesInConfigured])]

/-- The S-NSSAIs of each NSAG are part of the configured NSSAI. -/
abbrev nsagContents : Rule (Step nwGivesNsag) where
  sources := [⟨"24.501", "4.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nsagContentsCases
  demands x := x.done = true
  respected := { facts := [], deed := nsagSlicesInConfigured, done := true }
  broken := { facts := [], deed := nsagSlicesInConfigured, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsagContents.watch : Watch nsagContents where read := fun es => onlyAbout (nsagContentsCases.flatMap (·.2.2)) (networkSteps nwGivesNsag .whole es)

def nsagValidWithoutTaisCases : List StepCase :=
  [([nsagWithoutTais], [], [nsagValidInNetwork])]

/-- An NSAG without list of TAIs is valid in the network that sent it and its equivalent PLMNs. -/
abbrev nsagValidWithoutTais : Rule (Step ueUsesNsag) where
  sources := [⟨"24.501", "4.6.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nsagValidWithoutTaisCases
  demands x := x.done = true
  respected := { facts := [(nsagWithoutTais, true)], deed := nsagValidInNetwork, done := true }
  broken := { facts := [(nsagWithoutTais, true)], deed := nsagValidInNetwork, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsagValidWithoutTais.watch : Watch nsagValidWithoutTais where read := fun es => onlyAbout (nsagValidWithoutTaisCases.flatMap (·.2.2)) (ueSteps ueUsesNsag .whole es)

end FiveG.Nas
