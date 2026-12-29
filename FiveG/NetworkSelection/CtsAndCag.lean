import FiveG.NetworkSelection.Reading

/-! CTS fixed part selection, the "CAG information list", and what a phone may support (23.122 3.6, 3.8, 3.9). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## CTS fixed part selection -/

/-- In A/Gb mode, a CTS MS in CTS mode only, or in automatic mode with CTS preferred, that loses CTS coverage attempts periodically to select again a CTS fixed part. -/
abbrev ctsRetries : Rule (IdleDeed [ctsPeriodicAttempt]) where
  sources := [⟨"23.122", "3.6"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.is ctsMode ∧ x.is ctsCoverageLost
  demands x := x.done = true
  respected := { deed := ctsPeriodicAttempt, known := [inAGb, ctsMode, ctsCoverageLost] }
  broken := { deed := ctsPeriodicAttempt, done := false, known := [inAGb, ctsMode, ctsCoverageLost] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ctsRetries.watch : Watch ctsRetries where read := occasions [ctsPeriodicAttempt]

/-- To select a CTS fixed part, the CTS MS listens to the CTSBCH frequencies of all the fixed parts on which it is currently enrolled. -/
abbrev ctsListens : Rule (IdleDeed [listensToCtsbch]) where
  sources := [⟨"23.122", "3.6"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.is selectingCtsPart
  demands x := x.done = true
  respected := { deed := listensToCtsbch, known := [inAGb, selectingCtsPart] }
  broken := { deed := listensToCtsbch, done := false, known := [inAGb, selectingCtsPart] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ctsListens.watch : Watch ctsListens where read := occasions [listensToCtsbch]

/-- The CTS MS attaches to a CTS fixed part only when the C1_CTS criterion is greater than zero. -/
abbrev ctsAttachesAboveZero : Rule (IdleDeed [ctsAttachment]) where
  sources := [⟨"23.122", "3.6"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.done = true
  demands x := x.is ctsC1Positive
  respected := { deed := ctsAttachment, known := [inAGb, ctsC1Positive] }
  broken := { deed := ctsAttachment, known := [inAGb] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ctsAttachesAboveZero.watch : Watch ctsAttachesAboveZero where read := occasions [ctsAttachment]

/-- When the C2_CTS criterion falls below zero, the CTS MS considers itself to be no more under CTS coverage. -/
abbrev ctsLeavesBelowZero : Rule (IdleDeed [takesNoCtsCoverage]) where
  sources := [⟨"23.122", "3.6"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.is ctsC2Negative
  demands x := x.done = true
  respected := { deed := takesNoCtsCoverage, known := [inAGb, ctsC2Negative] }
  broken := { deed := takesNoCtsCoverage, done := false, known := [inAGb, ctsC2Negative] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ctsLeavesBelowZero.watch : Watch ctsLeavesBelowZero where read := occasions [takesNoCtsCoverage]

def ctsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inAGb), (.fact, ctsMode), (.cause, ctsCoverageLost), (.deed, ctsPeriodicAttempt)] ++
  story 6 "ue 2" [(.fact, isUe), (.fact, inAGb), (.fact, selectingCtsPart), (.deed, listensToCtsbch)] ++
  story 10 "ue 3" [(.fact, isUe), (.fact, inAGb), (.fact, ctsC1Positive), (.deed, ctsAttachment)] ++
  story 14 "ue 4" [(.fact, isUe), (.fact, inAGb), (.fact, ctsC2Negative), (.deed, takesNoCtsCoverage)]

def ctsSubject : Subject where
  title := "23.122: CTS fixed part selection"
  members := [⟨ctsRetries.watch⟩, ⟨ctsListens.watch⟩, ⟨ctsAttachesAboveZero.watch⟩, ⟨ctsLeavesBelowZero.watch⟩]
  scenario := ctsScenario
  together := Or.inr (by decide +kernel)

/-! ## The "CAG information list" -/

/-- Each entry of the "CAG information list" that the network provides contains a PLMN ID and an "Allowed CAG list" of zero or more CAG-IDs and, as an option, the indication that the phone is only allowed to access 5GS via CAG cells. A CAG-ID can be associated with time validity information, of one or more time periods, only if the phone supports enhanced CAG information. -/
abbrev cagEntryHolds : Rule CagListEntry where
  sources := [⟨"23.122", "3.8"⟩]
  strength := .must
  actors := ["HPLMN", "network"]
  applies _ := True
  demands x := x.plmn = true ∧ x.allowed.isSome = true ∧ (x.periods ≠ [] → x.enhanced = true) ∧ ∀ n ∈ x.periods, 1 ≤ n
  respected := { allowed := some 2, periods := [1], enhanced := true }
  broken := { allowed := some 2, periods := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagEntryHolds.watch : Watch cagEntryHolds where read := carried "provides the entry of the CAG information list"

/-- The network may provision a phone that supports CAG with a "CAG information list". The phone may also be pre-configured with one in the USIM, and the "Allowed CAG list" for the HPLMN or an EHPLMN there may contain a range of CAG-IDs. -/
abbrev cagListProvision : Rule (IdleDeed [givesCagToPhone, preconfiguresCag, preconfiguresCagRange]) where
  sources := [⟨"23.122", "3.8"⟩]
  strength := .may
  actors := ["HPLMN", "network"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := givesCagToPhone }
  broken := { deed := givesCagToPhone, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagListProvision.watch : Watch cagListProvision where read := occasions [givesCagToPhone, preconfiguresCag, preconfiguresCagRange]

/-- The "CAG information list" provisioned by the network is stored in the non-volatile memory of the ME. -/
abbrev cagListStored : Rule (IdleDeed [storesCagInNonVolatile]) where
  sources := [⟨"23.122", "3.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsCag ∧ x.is cagListProvisioned
  demands x := x.done = true
  respected := { deed := storesCagInNonVolatile, known := [supportsCag, cagListProvisioned] }
  broken := { deed := storesCagInNonVolatile, done := false, known := [supportsCag, cagListProvisioned] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagListStored.watch : Watch cagListStored where read := occasions [storesCagInNonVolatile]

/-- The ME may replace a range of CAG-IDs of the USIM by the individual CAG-IDs that match it, when it stores the list and when NAS provides it to AS. -/
abbrev cagRangeReplaced : Rule (IdleDeed [replacesCagRange]) where
  sources := [⟨"23.122", "3.8"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is supportsCag ∧ x.is usimListHasRange
  demands x := x.done = true
  respected := { deed := replacesCagRange, known := [supportsCag, usimListHasRange] }
  broken := { deed := replacesCagRange, done := false, known := [supportsCag, usimListHasRange] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagRangeReplaced.watch : Watch cagRangeReplaced where read := occasions [replacesCagRange]

/-- For a phone supporting CAG, the automatic CAG selection is performed as part of 4.4.3.1.1 when a PLMN is selected as described there, and the manual CAG selection as part of 4.4.3.1.2 when a PLMN is selected as described there. -/
abbrev cagSelectionInProcedures : Rule (IdleDeed [automaticCagSelection, manualCagSelection]) where
  sources := [⟨"23.122", "3.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsCag ∧ ((x.deed = automaticCagSelection ∧ x.is plmnSelectedAutomatically) ∨ (x.deed = manualCagSelection ∧ x.is plmnSelectedByUser))
  demands x := x.done = true
  respected := { deed := automaticCagSelection, known := [supportsCag, plmnSelectedAutomatically] }
  broken := { deed := automaticCagSelection, done := false, known := [supportsCag, plmnSelectedAutomatically] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagSelectionInProcedures.watch : Watch cagSelectionInProcedures where read := occasions [automaticCagSelection, manualCagSelection]

/-- NAS provides AS with the "CAG information list" if it is available, and with an updated one when its contents change, or when the time validity information of an entry of an "Allowed CAG list" starts or stops matching the current time. -/
abbrev cagListGoesToAs : Rule (IdleDeed [providesCagList]) where
  sources := [⟨"23.122", "3.8"⟩]
  strength := .must
  actors := ["NAS", "MS", "UE"]
  applies x := x.is supportsCag ∧ (x.is hasCagList ∨ x.is cagListChanges ∨ x.is cagValidityChanges)
  demands x := x.done = true
  respected := { deed := providesCagList, known := [supportsCag, hasCagList] }
  broken := { deed := providesCagList, done := false, known := [supportsCag, hasCagList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagListGoesToAs.watch : Watch cagListGoesToAs where read := occasions [providesCagList]

/-- The "CAG information list" that NAS provides to AS contains only the CAG-IDs authorized by the "Allowed CAG list". -/
abbrev onlyAuthorizedCagsGiven : Rule (IdleDeed [providesUnauthorizedCag]) where
  sources := [⟨"23.122", "3.8"⟩]
  strength := .must
  actors := ["NAS", "MS", "UE"]
  applies x := x.is aboutUnauthorizedCag
  demands x := x.done = false
  respected := { deed := providesUnauthorizedCag, done := false, known := [aboutUnauthorizedCag] }
  broken := { deed := providesUnauthorizedCag, known := [aboutUnauthorizedCag] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyAuthorizedCagsGiven.watch : Watch onlyAuthorizedCagsGiven where read := occasions [providesUnauthorizedCag]

/-- The indication that the phone is only allowed to access 5GS via CAG cells is not applicable in EPS. -/
abbrev cagOnlyNotInEps : Rule (IdleDeed [appliesCagOnly]) where
  sources := [⟨"23.122", "3.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inEps
  demands x := x.done = false
  respected := { deed := appliesCagOnly, done := false, known := [inEps] }
  broken := { deed := appliesCagOnly, known := [inEps] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagOnlyNotInEps.watch : Watch cagOnlyNotInEps where read := occasions [appliesCagOnly]

def cagInformationScenario : List Event :=
  story 1 "network 1" [(.fact, isUe), (.deed, givesCagToPhone)] ++
  story 3 "ue 2" [(.fact, isUe), (.fact, supportsCag), (.cause, cagListProvisioned), (.deed, storesCagInNonVolatile)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, supportsCag), (.fact, usimListHasRange), (.deed, replacesCagRange)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, supportsCag), (.cause, plmnSelectedAutomatically), (.deed, automaticCagSelection)] ++
  story 15 "ue 5" [(.fact, isUe), (.fact, supportsCag), (.fact, hasCagList), (.deed, providesCagList)] ++
  story 19 "ue 6" [(.fact, isUe), (.fact, aboutUnauthorizedCag), (.omission, providesUnauthorizedCag)] ++
  story 22 "ue 7" [(.fact, isUe), (.fact, inEps), (.omission, appliesCagOnly)] ++
  story 25 "network 8" [(.deed, givesCagEntry { allowed := some 2 })]

def cagInformationSubject : Subject where
  title := "23.122: CAG information list"
  members := [⟨cagEntryHolds.watch⟩, ⟨cagListProvision.watch⟩, ⟨cagListStored.watch⟩, ⟨cagRangeReplaced.watch⟩,
    ⟨cagSelectionInProcedures.watch⟩, ⟨cagListGoesToAs.watch⟩, ⟨onlyAuthorizedCagsGiven.watch⟩, ⟨cagOnlyNotInEps.watch⟩]
  scenario := cagInformationScenario
  together := Or.inr (by decide +kernel)

/-! ## What a phone may support -/

/-- The phone may support CAG, enhanced CAG information, onboarding services in SNPN and equivalent SNPNs, and may be enabled for SNPN. A phone enabled for SNPN may operate in SNPN access operation mode over 3GPP access, may support access to an SNPN using credentials from a credentials holder, and access to an SNPN providing access for localized services in SNPN. -/
abbrev cagAndSnpnOptions : Rule (IdleDeed [cagSupport, enhancedCagSupport, onboardingSupport, equivalentSnpnSupport, snpnEnabling, snpnModeOperation, credentialsHolderSupport, localizedSupport]) where
  sources := [⟨"23.122", "3.8"⟩, ⟨"23.122", "3.9"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := (x.deed ∈ [snpnModeOperation, credentialsHolderSupport, localizedSupport] → x.is enabledForSnpn)
  demands x := x.done = true
  respected := { deed := cagSupport }
  broken := { deed := cagSupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagAndSnpnOptions.watch : Watch cagAndSnpnOptions where read := occasions [cagSupport, enhancedCagSupport, onboardingSupport, equivalentSnpnSupport, snpnEnabling, snpnModeOperation, credentialsHolderSupport, localizedSupport]

/-- A phone that supports enhanced CAG information supports CAG. One that supports access to an SNPN providing access for localized services in SNPN supports access to an SNPN using credentials from a credentials holder. -/
abbrev supportsWhatIsImplied : Rule (IdleDeed [cagSupport, credentialsHolderSupport]) where
  sources := [⟨"23.122", "3.8"⟩, ⟨"23.122", "3.9"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = cagSupport ∧ x.is supportsEnhancedCag) ∨ (x.deed = credentialsHolderSupport ∧ x.is supportsLocalizedServices)
  demands x := x.done = true
  respected := { deed := cagSupport, known := [supportsEnhancedCag] }
  broken := { deed := cagSupport, done := false, known := [supportsEnhancedCag] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsWhatIsImplied.watch : Watch supportsWhatIsImplied where read := occasions [cagSupport, credentialsHolderSupport]

/-- Except for onboarding services in SNPN, a phone in SNPN access operation mode selects an SNPN for which it is configured with a subscriber identifier and credentials; an equivalent SNPN, if it supports equivalent SNPNs; or an SNPN which supports access using credentials from a credentials holder, if it supports this access. -/
abbrev whichSnpnIsSelected : Rule (IdleDeed [snpnChoice]) where
  sources := [⟨"23.122", "3.9"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ x.done = true
  demands x := x.is ownIdentityForSnpn ∨ (x.is supportsEquivalentSnpns ∧ x.is snpnIsEquivalent) ∨ (x.is supportsCredentialsHolder ∧ x.is snpnTakesCredentials)
  respected := { deed := snpnChoice, known := [snpnMode, ownIdentityForSnpn] }
  broken := { deed := snpnChoice, known := [snpnMode, snpnIsEquivalent] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def whichSnpnIsSelected.watch : Watch whichSnpnIsSelected where read := occasions [snpnChoice]

/-- For onboarding services in SNPN, the phone selects only an SNPN that indicates that onboarding is allowed and that, if the onboarding SNPN selection information is pre-configured, matches it. -/
abbrev whichOnboardingSnpn : Rule (IdleDeed [onboardingChoice]) where
  sources := [⟨"23.122", "3.9"⟩, ⟨"23.122", "4.9.3.1.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ¬ x.is snpnSelectedByUser ∧ x.done = true
  demands x := x.is onboardingAllowedThere ∧ (x.is hasOnboardingInformation → x.is matchesOnboardingInformation)
  respected := { deed := onboardingChoice, known := [onboardingAllowedThere] }
  broken := { deed := onboardingChoice, known := [onboardingAllowedThere, hasOnboardingInformation] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def whichOnboardingSnpn.watch : Watch whichOnboardingSnpn where read := occasions [onboardingChoice]

/-- An SNPN is selected for localized services in SNPN when the phone supports access to an SNPN providing access for them, this access is enabled, and the SNPN is selected according to bullet a0) of 4.9.3.1.1 or of 4.9.3.2.1, or is manually selected by the user with the validity information of the SNPN, or of GINs that it broadcasts, or both, met; not otherwise. -/
abbrev selectedForLocalizedServices : Rule (IdleDeed [takesAsLocalizedSelection]) where
  sources := [⟨"23.122", "3.9"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode
  demands x := x.done = (x.is supportsLocalizedServices && x.is localizedServicesEnabled && (x.is chosenByLocalizedBullet || (x.is snpnSelectedByUser && (x.is snpnValidityMet || x.is ginValidityMet))))
  respected := { deed := takesAsLocalizedSelection, known := [snpnMode, supportsLocalizedServices, localizedServicesEnabled, chosenByLocalizedBullet] }
  broken := { deed := takesAsLocalizedSelection, done := false, known := [snpnMode, supportsLocalizedServices, localizedServicesEnabled, chosenByLocalizedBullet] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedForLocalizedServices.watch : Watch selectedForLocalizedServices where read := occasions [takesAsLocalizedSelection]

def optionalSupportScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.deed, cagSupport)] ++
  story 3 "ue 2" [(.fact, isUe), (.fact, supportsEnhancedCag), (.deed, cagSupport)] ++
  story 6 "ue 3" [(.fact, isUe), (.fact, snpnMode), (.fact, ownIdentityForSnpn), (.deed, snpnChoice)] ++
  story 10 "ue 4" [(.fact, isUe), (.fact, onboardingAllowedThere), (.deed, onboardingChoice)] ++
  story 13 "ue 5" [(.fact, isUe), (.fact, snpnMode), (.fact, supportsLocalizedServices), (.fact, localizedServicesEnabled), (.fact, chosenByLocalizedBullet), (.deed, takesAsLocalizedSelection)]

def optionalSupportSubject : Subject where
  title := "23.122: what a phone may support"
  members := [⟨cagAndSnpnOptions.watch⟩, ⟨supportsWhatIsImplied.watch⟩, ⟨whichSnpnIsSelected.watch⟩, ⟨whichOnboardingSnpn.watch⟩,
    ⟨selectedForLocalizedServices.watch⟩]
  scenario := optionalSupportScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
