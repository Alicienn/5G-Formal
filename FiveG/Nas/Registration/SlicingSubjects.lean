import FiveG.Nas.Registration.Slicing
import FiveG.Nas.Story

/-! The subjects of: the slicing information that the AMF gives when it accepts an initial registration (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def regSlicing0Scenario : List Event :=
  story 1000 "Slici0p0r0c0" (know [isNetwork, nssaiAsked, someAskedAllowed] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsAllowedOfAsked] ++ ends)
  ++ story 1100 "Slici0p0r0c1" (know [isNetwork, nssaiAsked, someAskedAllowed, mappedOfAllowedKnown] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsMappedOfAllowed] ++ ends)
  ++ story 1200 "Slici0p0r1c0" (know [isNetwork] ++ lack [forUpdate, onboardingAsked] ++ on givesSlicesInAccept [putsRejectedInAccept] ++ ends)
  ++ story 1300 "Slici0p0r2c0" (know [isNetwork, onboardingAsked] ++ lack [forUpdate] ++ on givesSlicesInAccept [] [putsRejectedInAccept] ++ ends)
  ++ story 1400 "Slici0p0r3c0" (know [isNetwork, givesRejectedNow, uePutErNssai] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsRejectedInExtended] ++ ends)
  ++ story 1500 "Slici0p0r3c1" (know [isNetwork, givesRejectedNow] ++ lack [forUpdate, uePutErNssai] ++ on givesSlicesInAccept [putsRejectedInPlain] ++ ends)
  ++ story 1600 "Slici0p0r3c2" (know [isNetwork, givesRejectedNow] ++ lack [forUpdate] ++ on givesSlicesInAccept [rejectsRequestedOnes] ++ ends)
  ++ story 1700 "Slici0p0r4c0" (know [isNetwork, givesRejectedNow, uePutErNssai] ++ lack [forUpdate] ++ on givesSlicesInAccept [] [putsRejectedInPlain] ++ ends)
  ++ story 1800 "Slici0p0r4c1" (know [isNetwork, givesRejectedNow] ++ lack [forUpdate, uePutErNssai] ++ on givesSlicesInAccept [] [putsRejectedInExtended] ++ ends)
  ++ story 1900 "Slici0p0r4c2" (know [isNetwork, partOfMappedRefused] ++ lack [forUpdate, uePutErNssai] ++ on givesSlicesInAccept [] [rejectsSplitForPlmn, rejectsSplitForArea] ++ ends)
  ++ story 2000 "Slici0p0r5c0" (know [isNetwork, takesPartialSlices, partlyAllows] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsPartlyAllowed] ++ ends)
  ++ story 2100 "Slici0p0r5c1" (know [isNetwork, takesPartialSlices, partlyRefuses] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsPartlyRejected] ++ ends)
  ++ story 2200 "Slici0p0r6c0" (know [isNetwork, uePutErNssai, fullSliceAsked] ++ lack [forUpdate] ++ on givesSlicesInAccept [rejectsFullSlices] ++ ends)
  ++ story 2300 "Slici0p0r7c0" (know [isNetwork, uePutErNssai, fullSliceAsked] ++ lack [forUpdate] ++ on givesSlicesInAccept [givesSliceBackOff] ++ ends)
  ++ story 2400 "Slici0p0r8c0" (know [isNetwork, givesSliceBackOffNow] ++ lack [forUpdate] ++ on givesSlicesInAccept [spreadsSliceBackOffs] ++ ends)
  ++ story 2500 "Slici0p0r9c0" (know [isNetwork, fullSliceAsked] ++ lack [forUpdate, uePutErNssai] ++ on givesSlicesInAccept [rejectsFullForArea] ++ ends)
  ++ story 2600 "Slici0p0r10c0" (know [isNetwork, fullSliceAsked] ++ lack [forUpdate, uePutErNssai] ++ on givesSlicesInAccept [] [allowsFullSlices] ++ ends)

def regSlicing0Subject : Subject where
  title := "Allowed and rejected NSSAI in the acceptance of an initial registration"
  members := [⟨givesAllowedToRequest.watch⟩, ⟨mayGiveRejectedNssai.watch⟩, ⟨noRejectedInOnboarding.watch⟩, ⟨rejectedGoesInItsIe.watch⟩, ⟨rejectedNotInOtherIe.watch⟩, ⟨givesPartialNssais.watch⟩, ⟨handlesFullSlices.watch⟩, ⟨mayGiveSliceBackOff.watch⟩, ⟨shouldSpreadSliceBackOffs.watch⟩, ⟨shouldRejectFullForArea.watch⟩, ⟨shouldNotAllowFull.watch⟩]
  scenario := regSlicing0Scenario
  together := Or.inr (by decide +kernel)

def regSlicing1Scenario : List Event :=
  story 1000 "Slici1p0r0c0" (know [isNetwork, nssaaSaid, askedSubjectSlice, freeOrPassedAsked] ++ on givesSlicesInAccept [allowsFreeOrPassed] ++ ends)
  ++ story 1100 "Slici1p0r0c1" (know [isNetwork, nssaaSaid, askedSubjectSlice, nssaaDueForAsked] ++ on givesSlicesInAccept [putsPendingOfAsked] ++ ends)
  ++ story 1200 "Slici1p0r0c2" (know [isNetwork, nssaaSaid, askedSubjectSlice] ++ lack [givesAllowedNow] ++ on givesSlicesInAccept [saysNssaaToCome] ++ ends)
  ++ story 1300 "Slici1p0r1c0" (know [isNetwork, nssaaSaid, noneAskedAllowed, allDefaultsSubject] ++ lack [onboardingAsked, forUpdate] ++ on givesSlicesInAccept [saysNssaaToCome, putsPendingOfDefaults] [allowsNsacDefaults] ++ ends)
  ++ story 1400 "Slici1p0r1c1" (know [isNetwork, forUpdate, nssaaSaid, noneAskedAllowed, allDefaultsSubject] ++ lack [registeredForOnboarding, onlyPeriodic, nbN1] ++ on givesSlicesInAccept [saysNssaaToCome, putsPendingOfDefaults] [allowsNsacDefaults] ++ ends)
  ++ story 1500 "Slici1p0r1c2" (know [isNetwork, nssaaSaid, noneAskedAllowed, someDefaultFree] ++ lack [onboardingAsked, forUpdate] ++ on givesSlicesInAccept [allowsFreeDefaults] [allowsNsacDefaults] ++ ends)
  ++ story 1600 "Slici1p0r1c3" (know [isNetwork, forUpdate, nssaaSaid, noneAskedAllowed, someDefaultFree] ++ lack [registeredForOnboarding, onlyPeriodic, nbN1] ++ on givesSlicesInAccept [allowsFreeDefaults] [allowsNsacDefaults] ++ ends)
  ++ story 1700 "Slici1p0r1c4" (know [isNetwork, nssaaSaid, noneAskedAllowed, someDefaultFree, mappedNeeded] ++ lack [onboardingAsked, forUpdate] ++ on givesSlicesInAccept [allowsFreeDefaults, mapsFreeDefaults] [allowsNsacDefaults] ++ ends)
  ++ story 1800 "Slici1p0r1c5" (know [isNetwork, forUpdate, nssaaSaid, noneAskedAllowed, someDefaultFree, mappedNeeded] ++ lack [registeredForOnboarding, onlyPeriodic, nbN1] ++ on givesSlicesInAccept [allowsFreeDefaults, mapsFreeDefaults] [allowsNsacDefaults] ++ ends)
  ++ story 1900 "Slici1p0r1c6" (know [isNetwork, nssaaSaid, noneAskedAllowed, someDefaultFree, nssaaDueForDefaults] ++ lack [onboardingAsked, forUpdate] ++ on givesSlicesInAccept [allowsFreeDefaults, putsPendingOfDefaults] [allowsNsacDefaults] ++ ends)
  ++ story 2000 "Slici1p0r1c7" (know [isNetwork, forUpdate, nssaaSaid, noneAskedAllowed, someDefaultFree, nssaaDueForDefaults] ++ lack [registeredForOnboarding, onlyPeriodic, nbN1] ++ on givesSlicesInAccept [allowsFreeDefaults, putsPendingOfDefaults] [allowsNsacDefaults] ++ ends)
  ++ story 2100 "Slici1p0r2c0" (know [isNetwork, nssaaSaid, askedSubjectSlice] ++ on givesSlicesInAccept [putsPartlyRejected] ++ ends)
  ++ story 2200 "Slici1p0r2c1" (know [isNetwork, nssaaSaid, noneAskedAllowed, allDefaultsSubject] ++ lack [onboardingAsked, forUpdate] ++ on givesSlicesInAccept [saysNssaaToCome, putsPendingOfDefaults, putsPartlyRejected] [allowsNsacDefaults] ++ ends)
  ++ story 2300 "Slici1p0r2c2" (know [isNetwork, forUpdate, nssaaSaid, noneAskedAllowed, someDefaultFree] ++ lack [registeredForOnboarding, onlyPeriodic, nbN1] ++ on givesSlicesInAccept [allowsFreeDefaults, putsPartlyRejected] [allowsNsacDefaults] ++ ends)
  ++ story 2400 "Slici1p0r3c0" (know [isNetwork, givesPendingNow] ++ on givesSlicesInAccept [pendsAllDue] ++ ends)
  ++ story 2500 "Slici1p0r4c0" (know [isNetwork, noneAskedAllowed] ++ on givesSlicesInAccept [] [allowsNsacDefaults] ++ ends)
  ++ story 2600 "Slici1p0r5c0" (know [isNetwork, subscriptionHasNssrg, givesAllowedNow] ++ on givesSlicesInAccept [sharesOneNssrg] ++ ends)
  ++ story 2700 "Slici1p0r6c0" (know [isNetwork, askedOnlySubject, freeDefaultThere, uePutErNssai] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [rejectsSubjectSlices, allowsFreeDefaultsInEither] ++ ends)
  ++ story 2800 "Slici1p0r6c1" (know [isNetwork, askedOnlySubject, freeDefaultThere] ++ lack [nssaaSaid, partOfMappedSubject] ++ on givesSlicesInAccept [rejectsSubjectSlices, allowsFreeDefaultsInEither] ++ ends)
  ++ story 2900 "Slici1p0r6c2" (know [isNetwork, askedSubjectSlice, uePutErNssai] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [rejectsSubjectSlices] ++ ends)
  ++ story 3000 "Slici1p0r6c3" (know [isNetwork, askedSubjectSlice] ++ lack [nssaaSaid, partOfMappedSubject] ++ on givesSlicesInAccept [rejectsSubjectSlices] ++ ends)
  ++ story 3100 "Slici1p0r6c4" (know [isNetwork, askedSubjectSlice, freeOrPassedAsked] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [allowsFreeOrPassed] ++ ends)
  ++ story 3200 "Slici1p0r6c5" (know [isNetwork, askedSubjectSlice, refusesOthersAsked] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [rejectsOtherAsked] ++ ends)
  ++ story 3300 "Slici1p0r7c0" (know [isNetwork, askedSubjectSlice, partOfMappedSubject] ++ lack [nssaaSaid, uePutErNssai] ++ on givesSlicesInAccept [] [rejectsSubjectSlices] ++ ends)
  ++ story 3400 "Slici1p0r8c0" (know [isNetwork, askedOnlySubject, freeDefaultThere] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [allowsFreeDefaultsInEither] ++ ends)
  ++ story 3500 "Slici1p0r8c1" (know [isNetwork, askedOnlySubject, freeDefaultThere, mappedNeeded] ++ lack [nssaaSaid] ++ on givesSlicesInAccept [allowsFreeDefaultsInEither, mapsFreeDefaultsInEither] ++ ends)
  ++ story 3600 "Slici1p0r8c2" (know [isNetwork, noneAskedAllowed, freeDefaultThere] ++ lack [nssaaSaid, onboardingAsked, forUpdate] ++ on givesSlicesInAccept [allowsFreeDefaults, fitsAreaToSlices] [allowsNsacDefaults] ++ ends)
  ++ story 3700 "Slici1p0r8c3" (know [isNetwork, noneAskedAllowed, freeDefaultThere, mappedNeeded] ++ lack [nssaaSaid, onboardingAsked, forUpdate] ++ on givesSlicesInAccept [allowsFreeDefaults, fitsAreaToSlices, mapsFreeDefaults] [allowsNsacDefaults] ++ ends)
  ++ story 3800 "Slici1p0r8c4" (know [isNetwork, forUpdate, noneAskedAllowed, freeDefaultThere] ++ lack [nssaaSaid, registeredForOnboarding, onlyPeriodic, nbN1] ++ on givesSlicesInAccept [allowsFreeDefaults, fitsAreaToSlices] [allowsNsacDefaults] ++ ends)
  ++ story 3900 "Slici1p0r8c5" (know [isNetwork, forUpdate, noneAskedAllowed, freeDefaultThere, mappedNeeded] ++ lack [nssaaSaid, registeredForOnboarding, onlyPeriodic, nbN1] ++ on givesSlicesInAccept [allowsFreeDefaults, fitsAreaToSlices, mapsFreeDefaults] [allowsNsacDefaults] ++ ends)

def regSlicing1Subject : Subject where
  title := "Slice-specific authentication in the acceptance of an initial registration"
  members := [⟨answersSubjectSlices.watch⟩, ⟨answersWithDefaults.watch⟩, ⟨mayPartlyRejectWithPending.watch⟩, ⟨pendingIsComplete.watch⟩, ⟨noNsacDefaults.watch⟩, ⟨allowedShareNssrg.watch⟩, ⟨answersWithoutNssaa.watch⟩, ⟨splitSubjectIsNotRejected.watch⟩, ⟨givesFreeDefaults.watch⟩]
  scenario := regSlicing1Scenario
  together := Or.inr (by decide +kernel)

def regSlicing2Scenario : List Event :=
  story 1000 "Slici2p0r0c0" (know [isNetwork, newConfiguredThere] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1100 "Slici2p0r1c0" (know [isNetwork] ++ lack [forUpdate, nssaiAsked, onboardingAsked] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1200 "Slici2p0r1c1" (know [isNetwork, nssaiAsked, askedInvalidHere] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1300 "Slici2p0r1c2" (know [isNetwork, nssaiAsked, askedWrongMapped] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1400 "Slici2p0r1c3" (know [isNetwork, askedFromDefault] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1500 "Slici2p0r1c4" (know [isNetwork, nssaiAsked, askedWithoutCommonNssrg] ++ lack [forUpdate, gaveAllSubscribedSlices] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1600 "Slici2p0r1c5" (know [isNetwork, nssaiAsked, splitNssrgOverAccesses] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsNewConfigured] ++ ends)
  ++ story 1700 "Slici2p0r2c0" (know [isNetwork, givesConfiguredNow, subscriptionHasNssrg, uePutNssrg] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsNssrgInfo] ++ ends)
  ++ story 1800 "Slici2p0r2c1" (know [isNetwork, givesConfiguredNow, subscriptionHasNssrg] ++ lack [forUpdate, uePutNssrg] ++ on givesSlicesInAccept [fitsConfiguredToDefault] ++ ends)
  ++ story 1900 "Slici2p0r3c0" (know [isNetwork, uePutNssrg, nssrgDue] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsNssrgInfo] ++ ends)
  ++ story 2000 "Slici2p0r3c1" (know [isNetwork, takesSliceTimes, sliceTimesDue] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsSliceTimes] ++ ends)
  ++ story 2100 "Slici2p0r3c2" (know [isNetwork, takesSliceLocations, sliceLocationsDue] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsSliceLocations] ++ ends)
  ++ story 2200 "Slici2p0r3c3" (know [isNetwork, usageControlSaid, wantsOnDemandNssai] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsOnDemandNssai] ++ ends)
  ++ story 2300 "Slici2p0r3c4" (know [isNetwork, slicingSubscriptionNew] ++ lack [forUpdate] ++ on givesSlicesInAccept [saysSlicingSubscriptionNew] ++ ends)
  ++ story 2400 "Slici2p0r4c0" (know [isNetwork, uePutNsag3gpp] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsNsagInfo] ++ ends)
  ++ story 2500 "Slici2p0r5c0" (know [isNetwork] ++ lack [forUpdate] ++ on givesSlicesInAccept [] [givesFiveTaiLists] ++ ends)
  ++ story 2600 "Slici2p0r6c0" (know [isNetwork, providesAltMapping] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsAlternativeNssai] ++ ends)
  ++ story 2700 "Slici2p0r6c1" (know [isNetwork, providesAltMapping, altMissingAllowed, altMissingConfigured] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsAlternativeNssai, putsAltInAllowed, putsAltInConfigured] ++ ends)
  ++ story 2800 "Slici2p0r6c2" (know [isNetwork, someReplacedBack] ++ lack [forUpdate, allReplacedBack] ++ on givesSlicesInAccept [putsAltWithoutBack] ++ ends)
  ++ story 2900 "Slici2p0r6c3" (know [isNetwork, allReplacedBack] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsEmptyAlt] ++ ends)
  ++ story 3000 "Slici2p0r6c4" (know [isNetwork, replacedLeftAos] ++ lack [forUpdate] ++ on givesSlicesInAccept [putsAllowedWithoutReplaced] ++ ends)
  ++ story 3200 "Slici2p0r8c0" (know [isNetwork] ++ lack [forUpdate, uePutNsag3gpp] ++ on givesSlicesInAccept [] [putsNsagInfo] ++ ends)

def regSlicing2Subject : Subject where
  title := "Configured NSSAI and information about slices in the acceptance of an initial registration"
  members := [⟨givesNewConfigured.watch⟩, ⟨mayGiveNewConfigured.watch⟩, ⟨fitsConfiguredToNssrg.watch⟩, ⟨updatesSliceInformation.watch⟩, ⟨mayGiveNsagInfo.watch⟩, ⟨limitsNsagTaiLists.watch⟩, ⟨replacementInAccept.watch⟩, ⟨noNsagUnasked.watch⟩]
  scenario := regSlicing2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
