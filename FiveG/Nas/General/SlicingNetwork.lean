import FiveG.Nas.General.Vocabulary

/-! What the network signals about network slices (24.501 4.6.1, 4.6.2.1) -/
namespace FiveG.Nas

def mapsSlicesWhenNeededCases : List StepCase :=
  [([roamingUe], [], [givesMappedSlices]),
   ([inOtherCodeEhplmn, ehplmnSlicesDiffer], [roamingUe, inImsiHome], [givesMappedSlices]),
   ([snpnMode, inNonSubscribedSnpn], [], [givesMappedSlices]),
   ([inOtherCodeEhplmn, mappedGivenAtAll], [roamingUe, inImsiHome], [givesMappedSlices])]

/-- Roaming, in an EHPLMN whose code is not that of the IMSI and whose configured values differ from the mapped ones, or in a non-subscribed SNPN, the network gives a mapped S-NSSAI for each S-NSSAI of the serving network in the configured, allowed, partially allowed, partially rejected, alternative and pending NSSAI and in the NSSRG information that it signals; in such an EHPLMN where the values do not differ, it does so too if it gives mapped S-NSSAIs at all. -/
abbrev mapsSlicesWhenNeeded : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase mapsSlicesWhenNeededCases
  demands x := x.done = true
  respected := { facts := [(roamingUe, true)], deed := givesMappedSlices, done := true }
  broken := { facts := [(roamingUe, true)], deed := givesMappedSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mapsSlicesWhenNeeded.watch : Watch mapsSlicesWhenNeeded where read := fun es => onlyAbout (mapsSlicesWhenNeededCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def extendedRejectedMappedCases : List StepCase :=
  [([roamingUe, givingExtendedRejected], [], [extendedHasMapped]),
   ([inOtherCodeEhplmn, ehplmnSlicesDiffer, givingExtendedRejected], [roamingUe, inImsiHome], [extendedHasMapped]),
   ([snpnMode, inNonSubscribedSnpn, givingExtendedRejected], [], [extendedHasMapped]),
   ([inOtherCodeEhplmn, mappedGivenAtAll, givingExtendedRejected], [roamingUe, inImsiHome], [extendedHasMapped])]

/-- In the same cases, an Extended rejected NSSAI IE gives, in the rejected NSSAI for the current PLMN or SNPN, for the current registration area, or for the maximum number of UEs, S-NSSAIs of the current PLMN each with its mapped S-NSSAI. -/
abbrev extendedRejectedMapped : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase extendedRejectedMappedCases
  demands x := x.done = true
  respected := { facts := [(roamingUe, true), (givingExtendedRejected, true)], deed := extendedHasMapped, done := true }
  broken := { facts := [(roamingUe, true), (givingExtendedRejected, true)], deed := extendedHasMapped, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedRejectedMapped.watch : Watch extendedRejectedMapped where read := fun es => onlyAbout (extendedRejectedMappedCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def nssaaRejectedIsHomeCases : List StepCase :=
  [([givingNssaaRejected], [], [nssaaRejectedFromHome])]

/-- The S-NSSAIs of the rejected NSSAI for the failed or revoked NSSAA are S-NSSAIs of the HPLMN. -/
abbrev nssaaRejectedIsHome : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nssaaRejectedIsHomeCases
  demands x := x.done = true
  respected := { facts := [(givingNssaaRejected, true)], deed := nssaaRejectedFromHome, done := true }
  broken := { facts := [(givingNssaaRejected, true)], deed := nssaaRejectedFromHome, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaaRejectedIsHome.watch : Watch nssaaRejectedIsHome where read := fun es => onlyAbout (nssaaRejectedIsHomeCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def noMappedAtHomeCases : List StepCase :=
  [([inImsiHome], [roamingUe, snpnMode], [givesMappedSlices])]

/-- In the HPLMN, or in an EHPLMN whose PLMN code is the one derived from the IMSI, the network gives no mapped S-NSSAI. -/
abbrev noMappedAtHome : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noMappedAtHomeCases
  demands x := x.done = false
  respected := { facts := [(inImsiHome, true), (roamingUe, false), (snpnMode, false)], deed := givesMappedSlices, done := false }
  broken := { facts := [(inImsiHome, true), (roamingUe, false), (snpnMode, false)], deed := givesMappedSlices, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMappedAtHome.watch : Watch noMappedAtHome where read := fun es => onlyAbout (noMappedAtHomeCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def mayOmitMappedInEhplmnCases : List StepCase :=
  [([inOtherCodeEhplmn], [ehplmnSlicesDiffer, roamingUe, inImsiHome], [leavesOutMapped])]

/-- In an EHPLMN whose PLMN code is not the one of the IMSI and whose configured values equal the mapped ones, the network may give no mapped S-NSSAI. -/
abbrev mayOmitMappedInEhplmn : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayOmitMappedInEhplmnCases
  demands x := x.done = true
  respected := { facts := [(inOtherCodeEhplmn, true), (ehplmnSlicesDiffer, false), (roamingUe, false), (inImsiHome, false)], deed := leavesOutMapped, done := true }
  broken := { facts := [(inOtherCodeEhplmn, true), (ehplmnSlicesDiffer, false), (roamingUe, false), (inImsiHome, false)], deed := leavesOutMapped, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayOmitMappedInEhplmn.watch : Watch mayOmitMappedInEhplmn where read := fun es => onlyAbout (mayOmitMappedInEhplmnCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def mayConfigureSlicingCases : List StepCase :=
  [([], [snpnMode], [givesConfiguredNssai]),
   ([saidNssrg], [snpnMode], [givesNssrg]),
   ([saidUsageControl], [snpnMode], [givesOnDemand]),
   ([saidTimeValidity], [snpnMode], [givesTimeValidity]),
   ([saidLocationValidity], [snpnMode], [givesLocationValidity]),
   ([snpnMode], [forOnboarding], [givesConfiguredNssai]),
   ([snpnMode, saidNssrg], [forOnboarding], [givesNssrg]),
   ([snpnMode, saidTimeValidity], [forOnboarding], [givesTimeValidity]),
   ([snpnMode, saidUsageControl], [forOnboarding], [givesOnDemand]),
   ([snpnMode, saidLocationValidity], [forOnboarding], [givesLocationValidity])]

/-- A serving PLMN may configure the UE with a configured NSSAI for the PLMN, and with NSSRG information, on-demand NSSAI, S-NSSAI time validity or location validity information each if the UE indicated support of that feature; an SNPN may do the same for a UE that is neither registering nor registered for onboarding services. -/
abbrev mayConfigureSlicing : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayConfigureSlicingCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := givesConfiguredNssai, done := true }
  broken := { facts := [(snpnMode, false)], deed := givesConfiguredNssai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayConfigureSlicing.watch : Watch mayConfigureSlicing where read := fun es => onlyAbout (mayConfigureSlicingCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def noSlicingFeatureUnsaidCases : List StepCase :=
  [([], [saidNssrg], [givesNssrg]),
   ([], [saidUsageControl], [givesOnDemand]),
   ([], [saidTimeValidity], [givesTimeValidity]),
   ([], [saidLocationValidity], [givesLocationValidity])]

/-- The network gives no NSSRG information, on-demand NSSAI, S-NSSAI time validity or location validity information to a UE that did not indicate support of the matching feature. -/
abbrev noSlicingFeatureUnsaid : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩, ⟨"24.501", "4.6.2.8"⟩, ⟨"24.501", "4.6.2.9"⟩, ⟨"24.501", "4.6.2.10"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noSlicingFeatureUnsaidCases
  demands x := x.done = false
  respected := { facts := [(saidNssrg, false)], deed := givesNssrg, done := false }
  broken := { facts := [(saidNssrg, false)], deed := givesNssrg, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicingFeatureUnsaid.watch : Watch noSlicingFeatureUnsaid where read := fun es => onlyAbout (noSlicingFeatureUnsaidCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def noOnboardingSlicesCases : List StepCase :=
  [([snpnMode, forOnboarding], [], [givesConfiguredNssai]),
   ([snpnMode, forOnboarding], [], [givesAllowedNssai]),
   ([snpnMode, forOnboarding], [], [givesRejectedNssai]),
   ([snpnMode, forOnboarding], [], [givesNssrg]),
   ([snpnMode, forOnboarding], [], [givesOnDemand]),
   ([snpnMode, forOnboarding], [], [givesTimeValidity]),
   ([snpnMode, forOnboarding], [], [givesLocationValidity])]

/-- To a UE registering or registered for onboarding services in SNPN, the network gives no configured, allowed or rejected NSSAI, nor the other slicing information that it may give only to other UEs. -/
abbrev noOnboardingSlices : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩, ⟨"24.501", "4.6.2.1"⟩, ⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noOnboardingSlicesCases
  demands x := x.done = false
  respected := { facts := [(snpnMode, true), (forOnboarding, true)], deed := givesConfiguredNssai, done := false }
  broken := { facts := [(snpnMode, true), (forOnboarding, true)], deed := givesConfiguredNssai, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOnboardingSlices.watch : Watch noOnboardingSlices where read := fun es => onlyAbout (noOnboardingSlicesCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def mayGiveDefaultConfiguredCases : List StepCase :=
  [([], [snpnMode], [givesDefaultConfigured]),
   ([snpnMode], [], [givesDefaultConfigured])]

/-- The HPLMN may configure a single default configured NSSAI, valid in a PLMN where the UE has neither configured nor allowed NSSAI; in an SNPN, the credentials holder may configure one, associated with the selected entry of the list of subscriber data or with the PLMN subscription. -/
abbrev mayGiveDefaultConfigured : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .may
  actors := ["HPLMN", "credentials holder"]
  applies x := x.inCase mayGiveDefaultConfiguredCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := givesDefaultConfigured, done := true }
  broken := { facts := [(snpnMode, false)], deed := givesDefaultConfigured, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveDefaultConfigured.watch : Watch mayGiveDefaultConfigured where read := fun es => onlyAbout (mayGiveDefaultConfiguredCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def rejectedForPlmnOnlyInOwnAreaCases : List StepCase :=
  [([areaHasOtherPlmns], [], [sendsRejectedForPlmn])]

/-- The AMF sends a rejected NSSAI for the current PLMN only when the registration area has TAIs of the registered PLMN alone. -/
abbrev rejectedForPlmnOnlyInOwnArea : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectedForPlmnOnlyInOwnAreaCases
  demands x := x.done = false
  respected := { facts := [(areaHasOtherPlmns, true)], deed := sendsRejectedForPlmn, done := false }
  broken := { facts := [(areaHasOtherPlmns, true)], deed := sendsRejectedForPlmn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectedForPlmnOnlyInOwnArea.watch : Watch rejectedForPlmnOnlyInOwnArea where read := fun es => onlyAbout (rejectedForPlmnOnlyInOwnAreaCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def givesAlternativeWhenSupportedCases : List StepCase :=
  [([saidReplacement, mappingToGive], [], [givesAlternativeNssai])]

/-- To a UE that indicated support of network slice replacement, when the AMF decides to give the mapping between an S-NSSAI to be replaced and its alternative, the network gives the alternative NSSAI. -/
abbrev givesAlternativeWhenSupported : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩, ⟨"24.501", "4.6.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesAlternativeWhenSupportedCases
  demands x := x.done = true
  respected := { facts := [(saidReplacement, true), (mappingToGive, true)], deed := givesAlternativeNssai, done := true }
  broken := { facts := [(saidReplacement, true), (mappingToGive, true)], deed := givesAlternativeNssai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesAlternativeWhenSupported.watch : Watch givesAlternativeWhenSupported where read := fun es => onlyAbout (givesAlternativeWhenSupportedCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def noAlternativeUnsupportedCases : List StepCase :=
  [([], [saidReplacement], [givesAlternativeNssai])]

/-- No alternative NSSAI goes to a UE that did not indicate support of network slice replacement. -/
abbrev noAlternativeUnsupported : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩, ⟨"24.501", "4.6.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noAlternativeUnsupportedCases
  demands x := x.done = false
  respected := { facts := [(saidReplacement, false)], deed := givesAlternativeNssai, done := false }
  broken := { facts := [(saidReplacement, false)], deed := givesAlternativeNssai, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAlternativeUnsupported.watch : Watch noAlternativeUnsupported where read := fun es => onlyAbout (noAlternativeUnsupportedCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def partialListsLimitsCases : List StepCase :=
  [([givingBothPartial], [], [putsSliceInBothPartial]),
   ([], [], [exceedsSevenPartial]),
   ([], [], [exceedsEightAllowed])]

/-- An S-NSSAI is not in both the partially allowed and the partially rejected NSSAI; neither of them has more than seven S-NSSAIs; the allowed and partially allowed NSSAI together have no more than eight. -/
abbrev partialListsLimits : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase partialListsLimitsCases
  demands x := x.done = false
  respected := { facts := [(givingBothPartial, true)], deed := putsSliceInBothPartial, done := false }
  broken := { facts := [(givingBothPartial, true)], deed := putsSliceInBothPartial, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialListsLimits.watch : Watch partialListsLimits where read := fun es => onlyAbout (partialListsLimitsCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def noPartialUnsupportedCases : List StepCase :=
  [([], [saidPartial], [givesPartialLists])]

/-- No partially allowed or partially rejected NSSAI goes to a UE that did not indicate support of the partial network slice feature. -/
abbrev noPartialUnsupported : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩, ⟨"24.501", "4.6.2.11"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noPartialUnsupportedCases
  demands x := x.done = false
  respected := { facts := [(saidPartial, false)], deed := givesPartialLists, done := false }
  broken := { facts := [(saidPartial, false)], deed := givesPartialLists, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPartialUnsupported.watch : Watch noPartialUnsupported where read := fun es => onlyAbout (noPartialUnsupportedCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def partialAs46211Cases : List StepCase :=
  [([saidPartial, partialRequested], [], [handlesAsIn "4.6.2.11"])]

/-- For S-NSSAIs that a UE supporting the partial network slice feature requested, the AMF determines the partially allowed and partially rejected NSSAI as 4.6.2.11 says. -/
abbrev partialAs46211 : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase partialAs46211Cases
  demands x := x.done = true
  respected := { facts := [(saidPartial, true), (partialRequested, true)], deed := handlesAsIn "4.6.2.11", done := true }
  broken := { facts := [(saidPartial, true), (partialRequested, true)], deed := handlesAsIn "4.6.2.11", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialAs46211.watch : Watch partialAs46211 where read := fun es => onlyAbout (partialAs46211Cases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def noTwoAllowedOnOneMappedCases : List StepCase :=
  [([givingAllowed], [], [twoAllowedSameMapped])]

/-- No two S-NSSAIs of the allowed NSSAI are mapped to the same S-NSSAI of the HPLMN or of the subscribed SNPN. -/
abbrev noTwoAllowedOnOneMapped : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noTwoAllowedOnOneMappedCases
  demands x := x.done = false
  respected := { facts := [(givingAllowed, true)], deed := twoAllowedSameMapped, done := false }
  broken := { facts := [(givingAllowed, true)], deed := twoAllowedSameMapped, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTwoAllowedOnOneMapped.watch : Watch noTwoAllowedOnOneMapped where read := fun es => onlyAbout (noTwoAllowedOnOneMappedCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

end FiveG.Nas
