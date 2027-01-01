import FiveG.Nas.Registration.UpdateVocabulary

/-! The slicing information that the AMF gives when it accepts an initial registration (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def givesAllowedToRequestCases : List StepCase :=
  [([nssaiAsked, someAskedAllowed], [forUpdate], [putsAllowedOfAsked]),
   ([forUpdate, nssaiAsked, someAskedAllowed], [onlyPeriodic, nbN1], [putsAllowedOfAsked]),
   ([nssaiAsked, someAskedAllowed, mappedOfAllowedKnown], [forUpdate], [putsMappedOfAllowed]),
   ([forUpdate, nssaiAsked, someAskedAllowed, mappedOfAllowedKnown], [onlyPeriodic, nbN1], [putsMappedOfAllowed])]

/-- When the AMF allows one or more S-NSSAIs of the requested NSSAI, it includes the allowed NSSAI and, if available, the mapped S-NSSAIs of it that the requested NSSAI contained. -/
abbrev givesAllowedToRequest : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesAllowedToRequestCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (nssaiAsked, true), (someAskedAllowed, true)], deed := putsAllowedOfAsked, done := true }
  broken := { facts := [(forUpdate, false), (nssaiAsked, true), (someAskedAllowed, true)], deed := putsAllowedOfAsked, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesAllowedToRequest.watch : Watch givesAllowedToRequest where read := fun es => onlyAbout (givesAllowedToRequestCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def mayGiveRejectedNssaiCases : List StepCase :=
  [([], [onboardingAsked, forUpdate], [putsRejectedInAccept]),
   ([forUpdate], [registeredForOnboarding], [putsRejectedInAccept])]

/-- The AMF may include a rejected NSSAI if the registration is not for onboarding services in SNPN. -/
abbrev mayGiveRejectedNssai : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveRejectedNssaiCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (onboardingAsked, false)], deed := putsRejectedInAccept, done := true }
  broken := { facts := [(forUpdate, false), (onboardingAsked, false)], deed := putsRejectedInAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveRejectedNssai.watch : Watch mayGiveRejectedNssai where read := fun es => onlyAbout (mayGiveRejectedNssaiCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def noRejectedInOnboardingCases : List StepCase :=
  [([onboardingAsked], [forUpdate], [putsRejectedInAccept]),
   ([forUpdate, registeredForOnboarding], [], [putsRejectedInAccept])]

/-- The AMF includes no rejected NSSAI in the acceptance of a registration for onboarding services in SNPN. -/
abbrev noRejectedInOnboarding : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noRejectedInOnboardingCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (onboardingAsked, true)], deed := putsRejectedInAccept, done := false }
  broken := { facts := [(forUpdate, false), (onboardingAsked, true)], deed := putsRejectedInAccept, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRejectedInOnboarding.watch : Watch noRejectedInOnboarding where read := fun es => onlyAbout (noRejectedInOnboardingCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def rejectedGoesInItsIeCases : List StepCase :=
  [([givesRejectedNow, uePutErNssai], [], [putsRejectedInExtended]),
   ([givesRejectedNow], [uePutErNssai], [putsRejectedInPlain]),
   ([givesRejectedNow], [], [rejectsRequestedOnes])]

/-- The rejected NSSAI goes in the Extended rejected NSSAI IE if the UE set the ER-NSSAI bit, in the Rejected NSSAI IE otherwise; it has the requested S-NSSAIs that are rejected, with their causes. -/
abbrev rejectedGoesInItsIe : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectedGoesInItsIeCases
  demands x := x.done = true
  respected := { facts := [(givesRejectedNow, true), (uePutErNssai, true)], deed := putsRejectedInExtended, done := true }
  broken := { facts := [(givesRejectedNow, true), (uePutErNssai, true)], deed := putsRejectedInExtended, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectedGoesInItsIe.watch : Watch rejectedGoesInItsIe where read := fun es => onlyAbout (rejectedGoesInItsIeCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def rejectedNotInOtherIeCases : List StepCase :=
  [([givesRejectedNow, uePutErNssai], [], [putsRejectedInPlain]),
   ([givesRejectedNow], [uePutErNssai], [putsRejectedInExtended]),
   ([partOfMappedRefused], [uePutErNssai], [rejectsSplitForPlmn, rejectsSplitForArea])]

/-- A rejected NSSAI for a UE that set the ER-NSSAI bit does not go in the Rejected NSSAI IE, nor one for another UE in the Extended rejected NSSAI IE. For a UE that did not set the ER-NSSAI bit, the rejected NSSAI for the PLMN or SNPN and that for the registration area leave out an S-NSSAI of which only some mapped S-NSSAIs are not allowed. -/
abbrev rejectedNotInOtherIe : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectedNotInOtherIeCases
  demands x := x.done = false
  respected := { facts := [(givesRejectedNow, true), (uePutErNssai, true)], deed := putsRejectedInPlain, done := false }
  broken := { facts := [(givesRejectedNow, true), (uePutErNssai, true)], deed := putsRejectedInPlain, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectedNotInOtherIe.watch : Watch rejectedNotInOtherIe where read := fun es => onlyAbout (rejectedNotInOtherIeCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def givesPartialNssaisCases : List StepCase :=
  [([takesPartialSlices, partlyAllows], [], [putsPartlyAllowed]),
   ([takesPartialSlices, partlyRefuses], [], [putsPartlyRejected])]

/-- For a UE that supports partial network slice, the AMF includes the partially allowed and the partially rejected NSSAI when it determines that requested S-NSSAIs belong there. -/
abbrev givesPartialNssais : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesPartialNssaisCases
  demands x := x.done = true
  respected := { facts := [(takesPartialSlices, true), (partlyAllows, true)], deed := putsPartlyAllowed, done := true }
  broken := { facts := [(takesPartialSlices, true), (partlyAllows, true)], deed := putsPartlyAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPartialNssais.watch : Watch givesPartialNssais where read := fun es => onlyAbout (givesPartialNssaisCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def handlesFullSlicesCases : List StepCase :=
  [([uePutErNssai, fullSliceAsked], [], [rejectsFullSlices])]

/-- For a UE that supports the extended rejected NSSAI, requested S-NSSAIs that have reached the maximum number of UEs go in the Extended rejected NSSAI IE with this cause. -/
abbrev handlesFullSlices : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handlesFullSlicesCases
  demands x := x.done = true
  respected := { facts := [(uePutErNssai, true), (fullSliceAsked, true)], deed := rejectsFullSlices, done := true }
  broken := { facts := [(uePutErNssai, true), (fullSliceAsked, true)], deed := rejectsFullSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesFullSlices.watch : Watch handlesFullSlices where read := fun es => onlyAbout (handlesFullSlicesCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def mayGiveSliceBackOffCases : List StepCase :=
  [([uePutErNssai, fullSliceAsked], [], [givesSliceBackOff])]

/-- The AMF may add a back-off timer value for each S-NSSAI rejected so. -/
abbrev mayGiveSliceBackOff : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveSliceBackOffCases
  demands x := x.done = true
  respected := { facts := [(uePutErNssai, true), (fullSliceAsked, true)], deed := givesSliceBackOff, done := true }
  broken := { facts := [(uePutErNssai, true), (fullSliceAsked, true)], deed := givesSliceBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveSliceBackOff.watch : Watch mayGiveSliceBackOff where read := fun es => onlyAbout (mayGiveSliceBackOffCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def shouldSpreadSliceBackOffsCases : List StepCase :=
  [([givesSliceBackOffNow], [], [spreadsSliceBackOffs])]

/-- The network should choose the back-off timer values of the S-NSSAIs rejected for the maximum number of UEs so that the timeouts of the UEs are not synchronised. -/
abbrev shouldSpreadSliceBackOffs : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase shouldSpreadSliceBackOffsCases
  demands x := x.done = true
  respected := { facts := [(givesSliceBackOffNow, true)], deed := spreadsSliceBackOffs, done := true }
  broken := { facts := [(givesSliceBackOffNow, true)], deed := spreadsSliceBackOffs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldSpreadSliceBackOffs.watch : Watch shouldSpreadSliceBackOffs where read := fun es => onlyAbout (shouldSpreadSliceBackOffsCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def shouldRejectFullForAreaCases : List StepCase :=
  [([fullSliceAsked], [uePutErNssai], [rejectsFullForArea])]

/-- For a UE that does not indicate support for the extended rejected NSSAI, the AMF should reject the requested S-NSSAIs that have reached the maximum number of UEs as not available in the current registration area. -/
abbrev shouldRejectFullForArea : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldRejectFullForAreaCases
  demands x := x.done = true
  respected := { facts := [(fullSliceAsked, true), (uePutErNssai, false)], deed := rejectsFullForArea, done := true }
  broken := { facts := [(fullSliceAsked, true), (uePutErNssai, false)], deed := rejectsFullForArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldRejectFullForArea.watch : Watch shouldRejectFullForArea where read := fun es => onlyAbout (shouldRejectFullForAreaCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def shouldNotAllowFullCases : List StepCase :=
  [([fullSliceAsked], [uePutErNssai], [allowsFullSlices])]

/-- For a UE that does not indicate support for the extended rejected NSSAI, the AMF should not include in the allowed NSSAI the S-NSSAIs that have reached the maximum number of UEs. -/
abbrev shouldNotAllowFull : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldNotAllowFullCases
  demands x := x.done = false
  respected := { facts := [(fullSliceAsked, true), (uePutErNssai, false)], deed := allowsFullSlices, done := false }
  broken := { facts := [(fullSliceAsked, true), (uePutErNssai, false)], deed := allowsFullSlices, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldNotAllowFull.watch : Watch shouldNotAllowFull where read := fun es => onlyAbout (shouldNotAllowFullCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def answersSubjectSlicesCases : List StepCase :=
  [([nssaaSaid, askedSubjectSlice, freeOrPassedAsked], [], [allowsFreeOrPassed]),
   ([nssaaSaid, askedSubjectSlice, nssaaDueForAsked], [], [putsPendingOfAsked]),
   ([nssaaSaid, askedSubjectSlice], [givesAllowedNow], [saysNssaaToCome])]

/-- For a UE that supports network slice-specific authentication and authorization and requests S-NSSAIs subject to it, the AMF includes in the allowed or partially allowed NSSAI those not subject to it that are allowed and those for which it has succeeded, if any; in the pending NSSAI those for which it is to come or ongoing; and says that it will be performed if it gives no allowed NSSAI. -/
abbrev answersSubjectSlices : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase answersSubjectSlicesCases
  demands x := x.done = true
  respected := { facts := [(nssaaSaid, true), (askedSubjectSlice, true), (freeOrPassedAsked, true)], deed := allowsFreeOrPassed, done := true }
  broken := { facts := [(nssaaSaid, true), (askedSubjectSlice, true), (freeOrPassedAsked, true)], deed := allowsFreeOrPassed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersSubjectSlices.watch : Watch answersSubjectSlices where read := fun es => onlyAbout (answersSubjectSlicesCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def answersWithDefaultsCases : List StepCase :=
  [([nssaaSaid, noneAskedAllowed, allDefaultsSubject], [onboardingAsked, forUpdate], [saysNssaaToCome, putsPendingOfDefaults]),
   ([forUpdate, nssaaSaid, noneAskedAllowed, allDefaultsSubject], [registeredForOnboarding, onlyPeriodic, nbN1], [saysNssaaToCome, putsPendingOfDefaults]),
   ([nssaaSaid, noneAskedAllowed, someDefaultFree], [onboardingAsked, forUpdate], [allowsFreeDefaults]),
   ([forUpdate, nssaaSaid, noneAskedAllowed, someDefaultFree], [registeredForOnboarding, onlyPeriodic, nbN1], [allowsFreeDefaults]),
   ([nssaaSaid, noneAskedAllowed, someDefaultFree, mappedNeeded], [onboardingAsked, forUpdate], [mapsFreeDefaults]),
   ([forUpdate, nssaaSaid, noneAskedAllowed, someDefaultFree, mappedNeeded], [registeredForOnboarding, onlyPeriodic, nbN1], [mapsFreeDefaults]),
   ([nssaaSaid, noneAskedAllowed, someDefaultFree, nssaaDueForDefaults], [onboardingAsked, forUpdate], [putsPendingOfDefaults]),
   ([forUpdate, nssaaSaid, noneAskedAllowed, someDefaultFree, nssaaDueForDefaults], [registeredForOnboarding, onlyPeriodic, nbN1], [putsPendingOfDefaults])]

/-- For a UE that supports network slice-specific authentication and authorization, outside onboarding, when nothing requested is allowed or nothing was requested: if all default S-NSSAIs are subject to it and it has succeeded for none, the AMF says that it will be performed and gives them in the pending NSSAI; if some are free or have passed, the AMF gives these in the allowed NSSAI, also as mapped S-NSSAIs where these are required, and the others, if any, in the pending NSSAI. -/
abbrev answersWithDefaults : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase answersWithDefaultsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (nssaaSaid, true), (noneAskedAllowed, true), (allDefaultsSubject, true), (onboardingAsked, false)], deed := saysNssaaToCome, done := true }
  broken := { facts := [(forUpdate, false), (nssaaSaid, true), (noneAskedAllowed, true), (allDefaultsSubject, true), (onboardingAsked, false)], deed := saysNssaaToCome, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersWithDefaults.watch : Watch answersWithDefaults where read := fun es => onlyAbout (answersWithDefaultsCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def mayPartlyRejectWithPendingCases : List StepCase :=
  [([nssaaSaid, askedSubjectSlice], [], [putsPartlyRejected]),
   ([nssaaSaid, noneAskedAllowed, allDefaultsSubject], [onboardingAsked, forUpdate], [putsPartlyRejected]),
   ([forUpdate, nssaaSaid, noneAskedAllowed, someDefaultFree], [registeredForOnboarding, onlyPeriodic, nbN1], [putsPartlyRejected])]

/-- The AMF may also include the partially rejected NSSAI for a UE that supports network slice-specific authentication and authorization and requests S-NSSAIs subject to it, or for which nothing requested is allowed, outside onboarding: at an initial registration, when all default S-NSSAIs are subject to it and it has succeeded for none (5.5.1.2.4); at a mobility registration updating out of NB-N1 mode, when some default S-NSSAIs are not subject to it or have passed it (5.5.1.3.4). -/
abbrev mayPartlyRejectWithPending : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayPartlyRejectWithPendingCases
  demands x := x.done = true
  respected := { facts := [(nssaaSaid, true), (askedSubjectSlice, true)], deed := putsPartlyRejected, done := true }
  broken := { facts := [(nssaaSaid, true), (askedSubjectSlice, true)], deed := putsPartlyRejected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPartlyRejectWithPending.watch : Watch mayPartlyRejectWithPending where read := fun es => onlyAbout (mayPartlyRejectWithPendingCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def pendingIsCompleteCases : List StepCase :=
  [([givesPendingNow], [], [pendsAllDue])]

/-- A pending NSSAI has every S-NSSAI of the requested NSSAI, received over 3GPP access, non-3GPP access or both, whose slice-specific authentication and authorization, other than a repeated one, will be performed or is ongoing. -/
abbrev pendingIsComplete : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase pendingIsCompleteCases
  demands x := x.done = true
  respected := { facts := [(givesPendingNow, true)], deed := pendsAllDue, done := true }
  broken := { facts := [(givesPendingNow, true)], deed := pendsAllDue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingIsComplete.watch : Watch pendingIsComplete where read := fun es => onlyAbout (pendingIsCompleteCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def noNsacDefaultsCases : List StepCase :=
  [([noneAskedAllowed], [], [allowsNsacDefaults])]

/-- When nothing requested is allowed or nothing was requested, the allowed NSSAI has no default S-NSSAI subject to NSAC. -/
abbrev noNsacDefaults : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noNsacDefaultsCases
  demands x := x.done = false
  respected := { facts := [(noneAskedAllowed, true)], deed := allowsNsacDefaults, done := false }
  broken := { facts := [(noneAskedAllowed, true)], deed := allowsNsacDefaults, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNsacDefaults.watch : Watch noNsacDefaults where read := fun es => onlyAbout (noNsacDefaultsCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def allowedShareNssrgCases : List StepCase :=
  [([subscriptionHasNssrg, givesAllowedNow], [], [sharesOneNssrg])]

/-- If the subscription information has NSSRG information, the S-NSSAIs of the allowed NSSAI have a common NSSRG value. -/
abbrev allowedShareNssrg : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase allowedShareNssrgCases
  demands x := x.done = true
  respected := { facts := [(subscriptionHasNssrg, true), (givesAllowedNow, true)], deed := sharesOneNssrg, done := true }
  broken := { facts := [(subscriptionHasNssrg, true), (givesAllowedNow, true)], deed := sharesOneNssrg, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedShareNssrg.watch : Watch allowedShareNssrg where read := fun es => onlyAbout (allowedShareNssrgCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def answersWithoutNssaaCases : List StepCase :=
  [([askedOnlySubject, freeDefaultThere, uePutErNssai], [nssaaSaid], [rejectsSubjectSlices]),
   ([askedOnlySubject, freeDefaultThere], [nssaaSaid, partOfMappedSubject], [rejectsSubjectSlices]),
   ([askedSubjectSlice, uePutErNssai], [nssaaSaid], [rejectsSubjectSlices]),
   ([askedSubjectSlice], [nssaaSaid, partOfMappedSubject], [rejectsSubjectSlices]),
   ([askedSubjectSlice, freeOrPassedAsked], [nssaaSaid], [allowsFreeOrPassed]),
   ([askedSubjectSlice, refusesOthersAsked], [nssaaSaid], [rejectsOtherAsked])]

/-- For a UE that does not support slice-specific authentication and authorization, requested S-NSSAIs subject to it are rejected for the PLMN or SNPN, unless the UE did not set the ER-NSSAI bit and only some of the mapped S-NSSAIs are subject to it; the free ones requested are given as allowed or partially allowed, and the other ones rejected in the rejected NSSAI. -/
abbrev answersWithoutNssaa : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase answersWithoutNssaaCases
  demands x := x.done = true
  respected := { facts := [(askedOnlySubject, true), (freeDefaultThere, true), (uePutErNssai, true), (nssaaSaid, false)], deed := rejectsSubjectSlices, done := true }
  broken := { facts := [(askedOnlySubject, true), (freeDefaultThere, true), (uePutErNssai, true), (nssaaSaid, false)], deed := rejectsSubjectSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersWithoutNssaa.watch : Watch answersWithoutNssaa where read := fun es => onlyAbout (answersWithoutNssaaCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def splitSubjectIsNotRejectedCases : List StepCase :=
  [([askedSubjectSlice, partOfMappedSubject], [nssaaSaid, uePutErNssai], [rejectsSubjectSlices])]

/-- For a UE without support for network slice-specific authentication and authorization nor for the extended rejected NSSAI, a requested S-NSSAI of which only some mapped S-NSSAIs are subject to it is not rejected for being subject to it. -/
abbrev splitSubjectIsNotRejected : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase splitSubjectIsNotRejectedCases
  demands x := x.done = false
  respected := { facts := [(askedSubjectSlice, true), (partOfMappedSubject, true), (nssaaSaid, false), (uePutErNssai, false)], deed := rejectsSubjectSlices, done := false }
  broken := { facts := [(askedSubjectSlice, true), (partOfMappedSubject, true), (nssaaSaid, false), (uePutErNssai, false)], deed := rejectsSubjectSlices, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitSubjectIsNotRejected.watch : Watch splitSubjectIsNotRejected where read := fun es => onlyAbout (splitSubjectIsNotRejectedCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def givesFreeDefaultsCases : List StepCase :=
  [([askedOnlySubject, freeDefaultThere], [nssaaSaid], [allowsFreeDefaultsInEither]),
   ([askedOnlySubject, freeDefaultThere, mappedNeeded], [nssaaSaid], [mapsFreeDefaultsInEither]),
   ([noneAskedAllowed, freeDefaultThere], [nssaaSaid, onboardingAsked, forUpdate], [allowsFreeDefaults, fitsAreaToSlices]),
   ([noneAskedAllowed, freeDefaultThere, mappedNeeded], [nssaaSaid, onboardingAsked, forUpdate], [mapsFreeDefaults]),
   ([forUpdate, noneAskedAllowed, freeDefaultThere], [nssaaSaid, registeredForOnboarding, onlyPeriodic, nbN1], [allowsFreeDefaults, fitsAreaToSlices]),
   ([forUpdate, noneAskedAllowed, freeDefaultThere, mappedNeeded], [nssaaSaid, registeredForOnboarding, onlyPeriodic, nbN1], [mapsFreeDefaults])]

/-- For a UE that does not support network slice-specific authentication and authorization, when default S-NSSAIs not subject to it are available: if only S-NSSAIs subject to it are requested, the AMF gives these default ones in the allowed or the partially allowed NSSAI, also as mapped S-NSSAIs where these are required. Outside onboarding, if nothing requested is allowed or nothing was requested, at an initial registration or at a mobility registration updating out of NB-N1 mode, it gives them in the allowed NSSAI, also as mapped S-NSSAIs, and chooses a registration area where all S-NSSAIs of the allowed NSSAI are available. -/
abbrev givesFreeDefaults : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesFreeDefaultsCases
  demands x := x.done = true
  respected := { facts := [(askedOnlySubject, true), (freeDefaultThere, true), (nssaaSaid, false)], deed := allowsFreeDefaultsInEither, done := true }
  broken := { facts := [(askedOnlySubject, true), (freeDefaultThere, true), (nssaaSaid, false)], deed := allowsFreeDefaultsInEither, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesFreeDefaults.watch : Watch givesFreeDefaults where read := fun es => onlyAbout (givesFreeDefaultsCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def givesNewConfiguredCases : List StepCase :=
  [([newConfiguredThere], [], [putsNewConfigured])]

/-- The AMF includes a new configured NSSAI for the PLMN or SNPN if it has one. -/
abbrev givesNewConfigured : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesNewConfiguredCases
  demands x := x.done = true
  respected := { facts := [(newConfiguredThere, true)], deed := putsNewConfigured, done := true }
  broken := { facts := [(newConfiguredThere, true)], deed := putsNewConfigured, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesNewConfigured.watch : Watch givesNewConfigured where read := fun es => onlyAbout (givesNewConfiguredCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def mayGiveNewConfiguredCases : List StepCase :=
  [([], [nssaiAsked, onboardingAsked, forUpdate], [putsNewConfigured]),
   ([forUpdate], [nssaiAsked, registeredForOnboarding], [putsNewConfigured]),
   ([nssaiAsked, askedInvalidHere], [], [putsNewConfigured]),
   ([nssaiAsked, askedWrongMapped], [], [putsNewConfigured]),
   ([askedFromDefault], [], [putsNewConfigured]),
   ([nssaiAsked, askedWithoutCommonNssrg], [gaveAllSubscribedSlices], [putsNewConfigured]),
   ([nssaiAsked, splitNssrgOverAccesses], [], [putsNewConfigured]),
   ([forUpdate, registrationRequestHad "a mapped 5G-GUTI in the 5GS mobile identity IE"], [registrationRequestHad "an additional GUTI"], [putsNewConfigured]),
   ([forUpdate, registrationRequestHad "an additional GUTI of another PLMN or SNPN"], [], [putsNewConfigured]),
   ([forUpdate, registrationRequestHad "the Requested mapped NSSAI IE"], [], [putsNewConfigured])]

/-- The AMF may include a new configured NSSAI when the request had no requested NSSAI, outside onboarding; when the requested NSSAI has an S-NSSAI that is not valid there, or incorrect mapped S-NSSAIs, or was created from the default configured NSSAI; or when its S-NSSAIs share no NSSRG value, unless the UE does not support NSSRG and has got all subscribed S-NSSAIs on an indication of the UDM, or share none with the allowed NSSAI of the other access. -/
abbrev mayGiveNewConfigured : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveNewConfiguredCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (nssaiAsked, false), (onboardingAsked, false)], deed := putsNewConfigured, done := true }
  broken := { facts := [(forUpdate, false), (nssaiAsked, false), (onboardingAsked, false)], deed := putsNewConfigured, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveNewConfigured.watch : Watch mayGiveNewConfigured where read := fun es => onlyAbout (mayGiveNewConfiguredCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def fitsConfiguredToNssrgCases : List StepCase :=
  [([givesConfiguredNow, subscriptionHasNssrg, uePutNssrg], [], [putsNssrgInfo]),
   ([givesConfiguredNow, subscriptionHasNssrg], [uePutNssrg], [fitsConfiguredToDefault])]

/-- With a new configured NSSAI and NSSRG information in the subscription, the AMF adds the NSSRG information for a UE that set the NSSRG bit; for another UE, the configured NSSAI has only S-NSSAIs with all the NSSRG values of the default S-NSSAIs or, on an indication of the UDM, all subscribed S-NSSAIs. -/
abbrev fitsConfiguredToNssrg : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase fitsConfiguredToNssrgCases
  demands x := x.done = true
  respected := { facts := [(givesConfiguredNow, true), (subscriptionHasNssrg, true), (uePutNssrg, true)], deed := putsNssrgInfo, done := true }
  broken := { facts := [(givesConfiguredNow, true), (subscriptionHasNssrg, true), (uePutNssrg, true)], deed := putsNssrgInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fitsConfiguredToNssrg.watch : Watch fitsConfiguredToNssrg where read := fun es => onlyAbout (fitsConfiguredToNssrgCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def updatesSliceInformationCases : List StepCase :=
  [([uePutNssrg, nssrgDue], [], [putsNssrgInfo]),
   ([takesSliceTimes, sliceTimesDue], [], [putsSliceTimes]),
   ([takesSliceLocations, sliceLocationsDue], [], [putsSliceLocations]),
   ([usageControlSaid, wantsOnDemandNssai], [], [putsOnDemandNssai]),
   ([slicingSubscriptionNew], [], [saysSlicingSubscriptionNew])]

/-- The AMF includes the NSSRG, time validity and location validity information that it needs to update, for a UE that supports it; the on-demand NSSAI that it determines to provide to a UE that supports network slice usage control; and the change of the slicing subscription, if the UDM indicated it. -/
abbrev updatesSliceInformation : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase updatesSliceInformationCases
  demands x := x.done = true
  respected := { facts := [(uePutNssrg, true), (nssrgDue, true)], deed := putsNssrgInfo, done := true }
  broken := { facts := [(uePutNssrg, true), (nssrgDue, true)], deed := putsNssrgInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesSliceInformation.watch : Watch updatesSliceInformation where read := fun es => onlyAbout (updatesSliceInformationCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def mayGiveNsagInfoCases : List StepCase :=
  [([uePutNsag3gpp], [], [putsNsagInfo])]

/-- The AMF may include the NSAG information for a UE that set the NSAG bit over 3GPP access. -/
abbrev mayGiveNsagInfo : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveNsagInfoCases
  demands x := x.done = true
  respected := { facts := [(uePutNsag3gpp, true)], deed := putsNsagInfo, done := true }
  broken := { facts := [(uePutNsag3gpp, true)], deed := putsNsagInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveNsagInfo.watch : Watch mayGiveNsagInfo where read := fun es => onlyAbout (mayGiveNsagInfoCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def limitsNsagTaiListsCases : List StepCase :=
  [([], [], [givesFiveTaiLists])]

/-- At most four NSAG entries have a TAI list. -/
abbrev limitsNsagTaiLists : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase limitsNsagTaiListsCases
  demands x := x.done = false
  respected := { facts := [], deed := givesFiveTaiLists, done := false }
  broken := { facts := [], deed := givesFiveTaiLists, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitsNsagTaiLists.watch : Watch limitsNsagTaiLists where read := fun es => onlyAbout (limitsNsagTaiListsCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def replacementInAcceptCases : List StepCase :=
  [([providesAltMapping], [forUpdate], [putsAlternativeNssai]),
   ([providesAltMapping, altMissingAllowed], [forUpdate], [putsAltInAllowed]),
   ([providesAltMapping, altMissingConfigured], [forUpdate], [putsAltInConfigured]),
   ([someReplacedBack], [allReplacedBack, forUpdate], [putsAltWithoutBack]),
   ([allReplacedBack], [forUpdate], [putsEmptyAlt]),
   ([replacedLeftAos], [forUpdate], [putsAllowedWithoutReplaced])]

/-- At an initial registration, the AMF that gives a UE supporting slice replacement the mapping to an alternative S-NSSAI includes in the REGISTRATION ACCEPT the Alternative NSSAI IE, and the alternative S-NSSAI in the allowed or partially allowed NSSAI and in the configured NSSAI where the UE lacks it. When some replaced S-NSSAIs are available again, it gives an alternative NSSAI without them, and one of length zero when all are; when a replaced S-NSSAI is unsupported because the UE left its NS-AoS while its alternative is available, it gives the allowed and partially allowed NSSAI without it. -/
abbrev replacementInAccept : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase replacementInAcceptCases
  demands x := x.done = true
  respected := { facts := [(providesAltMapping, true), (forUpdate, false)], deed := putsAlternativeNssai, done := true }
  broken := { facts := [(providesAltMapping, true), (forUpdate, false)], deed := putsAlternativeNssai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacementInAccept.watch : Watch replacementInAccept where read := fun es => onlyAbout (replacementInAcceptCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def noNsagUnaskedCases : List StepCase :=
  [([], [uePutNsag3gpp, forUpdate], [putsNsagInfo])]

/-- At an initial registration, the AMF does not include the NSAG information IE unless the UE set the NSAG bit in a REGISTRATION REQUEST sent over 3GPP access. -/
abbrev noNsagUnasked : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noNsagUnaskedCases
  demands x := x.done = false
  respected := { facts := [(uePutNsag3gpp, false), (forUpdate, false)], deed := putsNsagInfo, done := false }
  broken := { facts := [(uePutNsag3gpp, false), (forUpdate, false)], deed := putsNsagInfo, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNsagUnasked.watch : Watch noNsagUnasked where read := fun es => onlyAbout (noNsagUnaskedCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

end FiveG.Nas
