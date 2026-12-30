import FiveG.Nas.General.SlicingNetwork
import FiveG.Nas.Story

/-! The subjects of what the network signals about network slices (24.501 4.6.1, 4.6.2.1) -/
namespace FiveG.Nas

def genSlicingNetwork0Scenario : List Event :=
  story 1000 "Sli0r0c0" (know [isNetwork, roamingUe] ++ on nwSignalsSlices [givesMappedSlices] ++ ends)
  ++ story 1100 "Sli0r0c1" (know [isNetwork, inOtherCodeEhplmn, ehplmnSlicesDiffer] ++ lack [roamingUe, inImsiHome] ++ on nwSignalsSlices [givesMappedSlices] ++ ends)
  ++ story 1200 "Sli0r0c2" (know [isNetwork, snpnMode, inNonSubscribedSnpn] ++ on nwSignalsSlices [givesMappedSlices] ++ ends)
  ++ story 1300 "Sli0r0c3" (know [isNetwork, inOtherCodeEhplmn, mappedGivenAtAll] ++ lack [roamingUe, inImsiHome] ++ on nwSignalsSlices [givesMappedSlices] ++ ends)
  ++ story 1400 "Sli0r1c0" (know [isNetwork, roamingUe, givingExtendedRejected] ++ on nwSignalsSlices [extendedHasMapped] ++ ends)
  ++ story 1500 "Sli0r1c1" (know [isNetwork, inOtherCodeEhplmn, ehplmnSlicesDiffer, givingExtendedRejected] ++ lack [roamingUe, inImsiHome] ++ on nwSignalsSlices [extendedHasMapped] ++ ends)
  ++ story 1600 "Sli0r1c2" (know [isNetwork, snpnMode, inNonSubscribedSnpn, givingExtendedRejected] ++ on nwSignalsSlices [extendedHasMapped] ++ ends)
  ++ story 1700 "Sli0r1c3" (know [isNetwork, inOtherCodeEhplmn, mappedGivenAtAll, givingExtendedRejected] ++ lack [roamingUe, inImsiHome] ++ on nwSignalsSlices [extendedHasMapped] ++ ends)
  ++ story 1800 "Sli0r2c0" (know [isNetwork, givingNssaaRejected] ++ on nwSignalsSlices [nssaaRejectedFromHome] ++ ends)
  ++ story 1900 "Sli0r3c0" (know [isNetwork, inImsiHome] ++ lack [roamingUe, snpnMode] ++ on nwSignalsSlices [] [givesMappedSlices] ++ ends)
  ++ story 2000 "Sli0r4c0" (know [isNetwork, inOtherCodeEhplmn] ++ lack [ehplmnSlicesDiffer, roamingUe, inImsiHome] ++ on nwSignalsSlices [leavesOutMapped] ++ ends)
  ++ story 2100 "Sli0r5c0" (know [isNetwork] ++ lack [snpnMode] ++ on nwSignalsSlices [givesConfiguredNssai] ++ ends)
  ++ story 2200 "Sli0r5c1" (know [isNetwork, saidNssrg] ++ lack [snpnMode] ++ on nwSignalsSlices [givesNssrg] ++ ends)
  ++ story 2300 "Sli0r5c2" (know [isNetwork, saidUsageControl] ++ lack [snpnMode] ++ on nwSignalsSlices [givesOnDemand] ++ ends)
  ++ story 2400 "Sli0r5c3" (know [isNetwork, saidTimeValidity] ++ lack [snpnMode] ++ on nwSignalsSlices [givesTimeValidity] ++ ends)
  ++ story 2500 "Sli0r5c4" (know [isNetwork, saidLocationValidity] ++ lack [snpnMode] ++ on nwSignalsSlices [givesLocationValidity] ++ ends)
  ++ story 2600 "Sli0r5c5" (know [isNetwork, snpnMode] ++ lack [forOnboarding] ++ on nwSignalsSlices [givesConfiguredNssai] ++ ends)
  ++ story 2700 "Sli0r5c6" (know [isNetwork, snpnMode, saidNssrg] ++ lack [forOnboarding] ++ on nwSignalsSlices [givesNssrg] ++ ends)
  ++ story 2800 "Sli0r5c7" (know [isNetwork, snpnMode, saidTimeValidity] ++ lack [forOnboarding] ++ on nwSignalsSlices [givesTimeValidity] ++ ends)
  ++ story 2900 "Sli0r5c8" (know [isNetwork, snpnMode, saidUsageControl] ++ lack [forOnboarding] ++ on nwSignalsSlices [givesOnDemand] ++ ends)
  ++ story 3000 "Sli0r5c9" (know [isNetwork, snpnMode, saidLocationValidity] ++ lack [forOnboarding] ++ on nwSignalsSlices [givesLocationValidity] ++ ends)
  ++ story 3100 "Sli0r6c0" (know [isNetwork] ++ lack [saidNssrg] ++ on nwSignalsSlices [] [givesNssrg] ++ ends)
  ++ story 3200 "Sli0r6c1" (know [isNetwork] ++ lack [saidUsageControl] ++ on nwSignalsSlices [] [givesOnDemand] ++ ends)
  ++ story 3300 "Sli0r6c2" (know [isNetwork] ++ lack [saidTimeValidity] ++ on nwSignalsSlices [] [givesTimeValidity] ++ ends)
  ++ story 3400 "Sli0r6c3" (know [isNetwork] ++ lack [saidLocationValidity] ++ on nwSignalsSlices [] [givesLocationValidity] ++ ends)
  ++ story 3500 "Sli0r7c0" (know [isNetwork, snpnMode, forOnboarding] ++ on nwSignalsSlices [] [givesConfiguredNssai] ++ ends)
  ++ story 3600 "Sli0r7c1" (know [isNetwork, snpnMode, forOnboarding] ++ on nwSignalsSlices [] [givesAllowedNssai] ++ ends)
  ++ story 3700 "Sli0r7c2" (know [isNetwork, snpnMode, forOnboarding] ++ on nwSignalsSlices [] [givesRejectedNssai] ++ ends)
  ++ story 3800 "Sli0r7c3" (know [isNetwork, snpnMode, forOnboarding] ++ on nwSignalsSlices [] [givesNssrg] ++ ends)
  ++ story 3900 "Sli0r7c4" (know [isNetwork, snpnMode, forOnboarding] ++ on nwSignalsSlices [] [givesOnDemand] ++ ends)
  ++ story 4000 "Sli0r7c5" (know [isNetwork, snpnMode, forOnboarding] ++ on nwSignalsSlices [] [givesTimeValidity] ++ ends)
  ++ story 4100 "Sli0r7c6" (know [isNetwork, snpnMode, forOnboarding] ++ on nwSignalsSlices [] [givesLocationValidity] ++ ends)

def genSlicingNetwork0Subject : Subject where
  title := "What the network signals about network slices, part 1"
  members := [⟨mapsSlicesWhenNeeded.watch⟩, ⟨extendedRejectedMapped.watch⟩, ⟨nssaaRejectedIsHome.watch⟩, ⟨noMappedAtHome.watch⟩, ⟨mayOmitMappedInEhplmn.watch⟩, ⟨mayConfigureSlicing.watch⟩, ⟨noSlicingFeatureUnsaid.watch⟩, ⟨noOnboardingSlices.watch⟩]
  scenario := genSlicingNetwork0Scenario
  together := Or.inr (by decide +kernel)

def genSlicingNetwork1Scenario : List Event :=
  story 1000 "Sli1r0c0" (know [isNetwork] ++ lack [snpnMode] ++ on nwSignalsSlices [givesDefaultConfigured] ++ ends)
  ++ story 1100 "Sli1r0c1" (know [isNetwork, snpnMode] ++ on nwSignalsSlices [givesDefaultConfigured] ++ ends)
  ++ story 1200 "Sli1r1c0" (know [isNetwork, areaHasOtherPlmns] ++ on nwSignalsSlices [] [sendsRejectedForPlmn] ++ ends)
  ++ story 1300 "Sli1r2c0" (know [isNetwork, saidReplacement, mappingToGive] ++ on nwSignalsSlices [givesAlternativeNssai] ++ ends)
  ++ story 1400 "Sli1r3c0" (know [isNetwork] ++ lack [saidReplacement] ++ on nwSignalsSlices [] [givesAlternativeNssai] ++ ends)
  ++ story 1500 "Sli1r4c0" (know [isNetwork, givingBothPartial] ++ on nwSignalsSlices [] [putsSliceInBothPartial] ++ ends)
  ++ story 1600 "Sli1r4c1" (know [isNetwork] ++ on nwSignalsSlices [] [exceedsSevenPartial] ++ ends)
  ++ story 1700 "Sli1r4c2" (know [isNetwork] ++ on nwSignalsSlices [] [exceedsEightAllowed] ++ ends)
  ++ story 1800 "Sli1r5c0" (know [isNetwork] ++ lack [saidPartial] ++ on nwSignalsSlices [] [givesPartialLists] ++ ends)
  ++ story 1900 "Sli1r6c0" (know [isNetwork, saidPartial, partialRequested] ++ on nwSignalsSlices [handlesAsIn "4.6.2.11"] ++ ends)
  ++ story 2000 "Sli1r7c0" (know [isNetwork, givingAllowed] ++ on nwSignalsSlices [] [twoAllowedSameMapped] ++ ends)

def genSlicingNetwork1Subject : Subject where
  title := "What the network signals about network slices, part 2"
  members := [⟨mayGiveDefaultConfigured.watch⟩, ⟨rejectedForPlmnOnlyInOwnArea.watch⟩, ⟨givesAlternativeWhenSupported.watch⟩, ⟨noAlternativeUnsupported.watch⟩, ⟨partialListsLimits.watch⟩, ⟨noPartialUnsupported.watch⟩, ⟨partialAs46211.watch⟩, ⟨noTwoAllowedOnOneMapped.watch⟩]
  scenario := genSlicingNetwork1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
