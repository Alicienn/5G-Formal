import FiveG.Nas.Registration.Slicing
import FiveG.Nas.Story

/-! The subjects of: the slicing information that the AMF gives when it accepts an initial registration (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def regSlicing0Scenario : List Event :=
  story 1000 "Slici0p0r0c0" (know [isNetwork, nssaiAsked, someAskedAllowed] ++ on givesSlicesInAccept [putsAllowedOfAsked] ++ ends)
  ++ story 1100 "Slici0p0r0c1" (know [isNetwork, nssaiAsked, someAskedAllowed, mappedOfAllowedKnown] ++ on givesSlicesInAccept [putsMappedOfAllowed] ++ ends)
  ++ story 1200 "Slici0p0r1c0" (know [isNetwork] ++ lack [onboardingAsked] ++ on givesSlicesInAccept [putsRejectedInAccept] ++ ends)
  ++ story 1300 "Slici0p0r2c0" (know [isNetwork, onboardingAsked] ++ on givesSlicesInAccept [] [putsRejectedInAccept] ++ ends)
  ++ story 1400 "Slici0p0r3c0" (know [isNetwork, givesRejectedNow, uePutErNssai] ++ on givesSlicesInAccept [putsRejectedInExtended] ++ ends)
  ++ story 1500 "Slici0p0r3c1" (know [isNetwork, givesRejectedNow] ++ lack [uePutErNssai] ++ on givesSlicesInAccept [putsRejectedInPlain] ++ ends)
  ++ story 1600 "Slici0p0r3c2" (know [isNetwork, givesRejectedNow] ++ on givesSlicesInAccept [rejectsRequestedOnes] ++ ends)
  ++ story 1700 "Slici0p0r4c0" (know [isNetwork, givesRejectedNow, uePutErNssai] ++ on givesSlicesInAccept [] [putsRejectedInPlain] ++ ends)
  ++ story 1800 "Slici0p0r4c1" (know [isNetwork, givesRejectedNow] ++ lack [uePutErNssai] ++ on givesSlicesInAccept [] [putsRejectedInExtended] ++ ends)
  ++ story 1900 "Slici0p0r4c2" (know [isNetwork, partOfMappedRefused] ++ lack [uePutErNssai] ++ on givesSlicesInAccept [] [rejectsSplitForPlmn, rejectsSplitForArea] ++ ends)
  ++ story 2000 "Slici0p0r5c0" (know [isNetwork, takesPartialSlices, partlyAllows] ++ on givesSlicesInAccept [putsPartlyAllowed] ++ ends)
  ++ story 2100 "Slici0p0r5c1" (know [isNetwork, takesPartialSlices, partlyRefuses] ++ on givesSlicesInAccept [putsPartlyRejected] ++ ends)
  ++ story 2200 "Slici0p0r6c0" (know [isNetwork, uePutErNssai, fullSliceAsked] ++ on givesSlicesInAccept [rejectsFullSlices] ++ ends)
  ++ story 2300 "Slici0p0r7c0" (know [isNetwork, uePutErNssai, fullSliceAsked] ++ on givesSlicesInAccept [givesSliceBackOff] ++ ends)
  ++ story 2400 "Slici0p0r8c0" (know [isNetwork, givesSliceBackOffNow] ++ on givesSlicesInAccept [spreadsSliceBackOffs] ++ ends)
  ++ story 2500 "Slici0p0r9c0" (know [isNetwork, fullSliceAsked] ++ lack [uePutErNssai] ++ on givesSlicesInAccept [rejectsFullForArea] ++ ends)
  ++ story 2600 "Slici0p0r10c0" (know [isNetwork, fullSliceAsked] ++ lack [uePutErNssai] ++ on givesSlicesInAccept [] [allowsFullSlices] ++ ends)

def regSlicing0Subject : Subject where
  title := "Allowed and rejected NSSAI in the acceptance of an initial registration"
  members := [⟨givesAllowedToRequest.watch⟩, ⟨mayGiveRejectedNssai.watch⟩, ⟨noRejectedInOnboarding.watch⟩, ⟨rejectedGoesInItsIe.watch⟩, ⟨rejectedNotInOtherIe.watch⟩, ⟨givesPartialNssais.watch⟩, ⟨handlesFullSlices.watch⟩, ⟨mayGiveSliceBackOff.watch⟩, ⟨shouldSpreadSliceBackOffs.watch⟩, ⟨shouldRejectFullForArea.watch⟩, ⟨shouldNotAllowFull.watch⟩]
  scenario := regSlicing0Scenario
  together := Or.inr (by decide +kernel)

def regSlicing1Scenario : List Event :=
  story 1000 "Slici1p0r0c0" (know [isNetwork, nssaaSaid, askedSubjectSlice, freeOrPassedAsked] ++ on givesSlicesInAccept [allowsFreeOrPassed] ++ ends)
  ++ story 1100 "Slici1p0r0c1" (know [isNetwork, nssaaSaid, askedSubjectSlice, nssaaDueForAsked] ++ on givesSlicesInAccept [putsPendingOfAsked] ++ ends)
  ++ story 1200 "Slici1p0r0c2" (know [isNetwork, nssaaSaid, askedSubjectSlice] ++ lack [givesAllowedNow] ++ on givesSlicesInAccept [saysNssaaToCome] ++ ends)
  ++ story 1300 "Slici1p0r1c0" (know [isNetwork, nssaaSaid, noneAskedAllowed, allDefaultsSubject] ++ lack [onboardingAsked] ++ on givesSlicesInAccept [saysNssaaToCome, putsPendingOfDefaults] ++ ends)
  ++ story 1400 "Slici1p0r1c1" (know [isNetwork, nssaaSaid, noneAskedAllowed, someDefaultFree] ++ lack [onboardingAsked] ++ on givesSlicesInAccept [allowsFreeDefaults] ++ ends)
  ++ story 1500 "Slici1p0r1c2" (know [isNetwork, nssaaSaid, noneAskedAllowed, someDefaultFree, mappedNeeded] ++ lack [onboardingAsked] ++ on givesSlicesInAccept [mapsFreeDefaults] ++ ends)
  ++ story 1600 "Slici1p0r1c3" (know [isNetwork, nssaaSaid, noneAskedAllowed, someDefaultFree, nssaaDueForDefaults] ++ lack [onboardingAsked] ++ on givesSlicesInAccept [putsPendingOfDefaults] ++ ends)
  ++ story 1700 "Slici1p0r2c0" (know [isNetwork, nssaaSaid, askedSubjectSlice] ++ on givesSlicesInAccept [putsPartlyRejected] ++ ends)
  ++ story 1800 "Slici1p0r2c1" (know [isNetwork, nssaaSaid, noneAskedAllowed, allDefaultsSubject] ++ lack [onboardingAsked] ++ on givesSlicesInAccept [putsPartlyRejected] ++ ends)
  ++ story 1900 "Slici1p0r3c0" (know [isNetwork, givesPendingNow] ++ on givesSlicesInAccept [pendsAllDue] ++ ends)
  ++ story 2000 "Slici1p0r4c0" (know [isNetwork, noneAskedAllowed] ++ on givesSlicesInAccept [] [allowsNsacDefaults] ++ ends)
  ++ story 2100 "Slici1p0r5c0" (know [isNetwork, subscriptionHasNssrg, givesAllowedNow] ++ on givesSlicesInAccept [sharesOneNssrg] ++ ends)
  ++ story 2200 "Slici1p0r6c0" (know [isNetwork, askedOnlySubject, freeDefaultThere, uePutErNssai] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [rejectsSubjectSlices] ++ ends)
  ++ story 2300 "Slici1p0r6c1" (know [isNetwork, askedOnlySubject, freeDefaultThere] ++ lack [nssaaSaid, partOfMappedSubject] ++ on givesSlicesInAccept [rejectsSubjectSlices] ++ ends)
  ++ story 2400 "Slici1p0r6c2" (know [isNetwork, askedSubjectSlice, uePutErNssai] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [rejectsSubjectSlices] ++ ends)
  ++ story 2500 "Slici1p0r6c3" (know [isNetwork, askedSubjectSlice] ++ lack [nssaaSaid, partOfMappedSubject] ++ on givesSlicesInAccept [rejectsSubjectSlices] ++ ends)
  ++ story 2600 "Slici1p0r6c4" (know [isNetwork, askedSubjectSlice, freeOrPassedAsked] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [allowsFreeOrPassed] ++ ends)
  ++ story 2700 "Slici1p0r6c5" (know [isNetwork, askedSubjectSlice, refusesOthersAsked] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [rejectsOtherAsked] ++ ends)
  ++ story 2800 "Slici1p0r7c0" (know [isNetwork, askedSubjectSlice, partOfMappedSubject] ++ lack [nssaaSaid, uePutErNssai] ++ on givesSlicesInAccept [] [rejectsSubjectSlices] ++ ends)
  ++ story 2900 "Slici1p0r8c0" (know [isNetwork, askedOnlySubject, freeDefaultThere] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [allowsFreeDefaults] ++ ends)
  ++ story 3000 "Slici1p0r8c1" (know [isNetwork, askedOnlySubject, freeDefaultThere, mappedNeeded] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [mapsFreeDefaults] ++ ends)
  ++ story 3100 "Slici1p0r8c2" (know [isNetwork, noneAskedAllowed, freeDefaultThere] ++ lack [nssaaSaid, onboardingAsked] ++ on givesSlicesInAccept [allowsFreeDefaults, fitsAreaToSlices] ++ ends)
  ++ story 3200 "Slici1p0r8c3" (know [isNetwork, noneAskedAllowed, freeDefaultThere, mappedNeeded] ++ lack [nssaaSaid, onboardingAsked] ++ on givesSlicesInAccept [mapsFreeDefaults] ++ ends)

def regSlicing1Subject : Subject where
  title := "Slice-specific authentication in the acceptance of an initial registration"
  members := [⟨answersSubjectSlices.watch⟩, ⟨answersWithDefaults.watch⟩, ⟨mayPartlyRejectWithPending.watch⟩, ⟨pendingIsComplete.watch⟩, ⟨noNsacDefaults.watch⟩, ⟨allowedShareNssrg.watch⟩, ⟨answersWithoutNssaa.watch⟩, ⟨splitSubjectIsNotRejected.watch⟩, ⟨givesFreeDefaults.watch⟩]
  scenario := regSlicing1Scenario
  together := Or.inr (by decide +kernel)

def regSlicing2Scenario : List Event :=
  story 1000 "Slici2p0r0c0" (know [isNetwork, newConfiguredThere] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1100 "Slici2p0r1c0" (know [isNetwork] ++ lack [nssaiAsked, onboardingAsked] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1200 "Slici2p0r1c1" (know [isNetwork, nssaiAsked, askedInvalidHere] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1300 "Slici2p0r1c2" (know [isNetwork, nssaiAsked, askedWrongMapped] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1400 "Slici2p0r1c3" (know [isNetwork, askedFromDefault] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1500 "Slici2p0r1c4" (know [isNetwork, nssaiAsked, askedWithoutCommonNssrg] ++ lack [gaveAllSubscribedSlices] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1600 "Slici2p0r1c5" (know [isNetwork, nssaiAsked, splitNssrgOverAccesses] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1700 "Slici2p0r2c0" (know [isNetwork, givesConfiguredNow, subscriptionHasNssrg, uePutNssrg] ++ on givesSlicesInAccept [putsNssrgInfo] ++ ends)
  ++ story 1800 "Slici2p0r2c1" (know [isNetwork, givesConfiguredNow, subscriptionHasNssrg] ++ lack [uePutNssrg] ++ on givesSlicesInAccept [fitsConfiguredToDefault] ++ ends)
  ++ story 1900 "Slici2p0r3c0" (know [isNetwork, uePutNssrg, nssrgDue] ++ on givesSlicesInAccept [putsNssrgInfo] ++ ends)
  ++ story 2000 "Slici2p0r3c1" (know [isNetwork, takesSliceTimes, sliceTimesDue] ++ on givesSlicesInAccept [putsSliceTimes] ++ ends)
  ++ story 2100 "Slici2p0r3c2" (know [isNetwork, takesSliceLocations, sliceLocationsDue] ++ on givesSlicesInAccept [putsSliceLocations] ++ ends)
  ++ story 2200 "Slici2p0r3c3" (know [isNetwork, usageControlSaid, wantsOnDemandNssai] ++ on givesSlicesInAccept [putsOnDemandNssai] ++ ends)
  ++ story 2300 "Slici2p0r3c4" (know [isNetwork, slicingSubscriptionNew] ++ on givesSlicesInAccept [saysSlicingSubscriptionNew] ++ ends)
  ++ story 2400 "Slici2p0r4c0" (know [isNetwork, uePutNsag3gpp] ++ on givesSlicesInAccept [putsNsagInfo] ++ ends)
  ++ story 2500 "Slici2p0r5c0" (know [isNetwork] ++ on givesSlicesInAccept [] [givesFiveTaiLists] ++ ends)

def regSlicing2Subject : Subject where
  title := "Configured NSSAI and information about slices in the acceptance of an initial registration"
  members := [⟨givesNewConfigured.watch⟩, ⟨mayGiveNewConfigured.watch⟩, ⟨fitsConfiguredToNssrg.watch⟩, ⟨updatesSliceInformation.watch⟩, ⟨mayGiveNsagInfo.watch⟩, ⟨limitsNsagTaiLists.watch⟩]
  scenario := regSlicing2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
