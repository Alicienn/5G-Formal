import FiveG.Nas.State.Storage
import FiveG.Nas.Story

/-! The subjects of: What the UE stores of 5GMM, and where (24.501 annex C). Then the rules about the same cause that never meet. -/
namespace FiveG.Nas

def storage0Scenario : List Event :=
  story 1000 "Storage0r0c0" (know [isUe, usimFileThere] ++ lack [emergencyOrECall] ++ on storesMm (usimParameters.map storesOnUsim) ++ ends)
  ++ story 1100 "Storage0r0c1" (know [isUe] ++ lack [usimFileThere, emergencyOrECall] ++ on storesMm (usimParameters.map storesInMe) ++ ends)
  ++ story 1200 "Storage0r1c0" (know [isUe] ++ lack [emergencyOrECall] ++ on storesMm (meParameters.map storesInMe) ++ ends)
  ++ story 1300 "Storage0r1c1" (know [isUe, supportsCag] ++ lack [emergencyOrECall] ++ on storesMm (cagParameters.map storesInMe) ++ ends)
  ++ story 1400 "Storage0r1c2" (know [isUe, supportsMintKinds] ++ lack [emergencyOrECall] ++ on storesMm ([storesHomeDisaster] ++ disasterParameters.map storesInMe) ++ ends)
  ++ story 1500 "Storage0r1c3" (know [isUe] ++ lack [emergencyOrECall] ++ on storesMm ([storesHomeSlices, tiesModesToAccess] ++ providerParameters.map tiesToProvider) ++ ends)
  ++ story 1600 "Storage0r1c4" (know [isUe, servedByVplmn] ++ lack [emergencyOrECall] ++ on storesMm [storesVisitedSlices] ++ ends)
  ++ story 1700 "Storage0r1c5" (know [isUe, keepsAllowed] ++ lack [emergencyOrECall] ++ on storesMm [storesAllowedHome] ++ ends)
  ++ story 1800 "Storage0r1c6" (know [isUe, keepsAllowed, servedByVplmn] ++ lack [emergencyOrECall] ++ on storesMm [storesAllowedVisited] ++ ends)
  ++ story 1900 "Storage0r2c0" (know [isUe] ++ lack [emergencyOrECall] ++ on storesMm (shouldParameters.map storesInMe) ++ ends)
  ++ story 2000 "Storage0r2c1" (know [isUe, vplmnListsApply] ++ lack [emergencyOrECall] ++ on storesMm [storesVisitedDisaster] ++ ends)
  ++ story 2100 "Storage0r3c0" (know [isUe] ++ lack [emergencyOrECall] ++ on storesMm (mayParameters.map storesInMe) ++ ends)
  ++ story 2200 "Storage0r4c0" (know [isUe, emergencyOrECall] ++ on storesMm [] (usimParameters.map storesOnUsim ++ usimParameters.map storesInMe ++ meParameters.map storesInMe ++ cagParameters.map storesInMe ++ disasterParameters.map storesInMe ++ shouldParameters.map storesInMe ++ mayParameters.map storesInMe) ++ ends)
  ++ story 2300 "Storage0r5c0" (know [isUe, emergencyOrECall] ++ on storesMm (usimParameters.map storesForNow ++ meParameters.map storesForNow) ++ ends)
  ++ story 2400 "Storage0r6c0" (know [isUe, emergencyEnds] ++ on emergencyStorageEnds (usimParameters.map dropsParameter ++ meParameters.map dropsParameter) ++ ends)
  ++ story 2500 "Storage0r6c1" (know [isUe, eCallStorageEnds] ++ on emergencyStorageEnds (usimParameters.map dropsParameter ++ meParameters.map dropsParameter) ++ ends)
  ++ story 2600 "Storage0r7c0" (know [isUe] ++ lack [supiMatches] ++ on usesStoredMm (supiParameters.map dropsParameter) ++ ends)
  ++ story 2700 "Storage0r8c0" (know [isUe] ++ lack [supiMatches] ++ on usesStoredMm [] (supiParameters.map usesParameter) ++ ends)
  ++ story 2800 "Storage0r8c1" (know [isUe] ++ lack [inProviderNetwork, inProviderEquivalent] ++ on usesStoredMm [] (equivalentParameters.map usesParameter) ++ ends)
  ++ story 2900 "Storage0r8c2" (know [isUe] ++ lack [inProviderNetwork] ++ on usesStoredMm [] (ownPlmnParameters.map usesParameter) ++ ends)

def storage0Subject : Subject where
  title := "What the UE stores of 5GMM, and where, part 1"
  members := [⟨usimKeepsMm.watch⟩, ⟨meKeepsMm.watch⟩, ⟨meShouldKeepMm.watch⟩, ⟨meMayKeepMm.watch⟩, ⟨emergencyKeepsNothing.watch⟩, ⟨emergencyKeepsForNow.watch⟩, ⟨temporaryDropped.watch⟩, ⟨otherSupiDrops.watch⟩, ⟨otherSupiUsesNot.watch⟩]
  scenario := storage0Scenario
  together := Or.inr (by decide +kernel)

def storage1Scenario : List Event :=
  story 1000 "Storage1r0c0" (know [isUe, kausfOnUsim] ++ lack [countersOnUsim] ++ on powersUpWithUsim [dropsKausf, setsNoKey] ++ ends)
  ++ story 1100 "Storage1r1c0" (know [isUe, severalRecords, firstContext] ++ lack [secondContext] ++ on contextRecorded [usesRecord1] ++ ends)
  ++ story 1200 "Storage1r1c1" (know [isUe, severalRecords, secondContext] ++ lack [firstContext] ++ on contextRecorded [usesRecord2] ++ ends)
  ++ story 1300 "Storage1r2c0" (know [isUe] ++ on radioIdComes [holds16RadioIds, tiesRadioConfiguration] ++ ends)
  ++ story 1400 "Storage1r2c1" (know [isUe, sameCombination] ++ on radioIdComes [replacesRadioId] ++ ends)
  ++ story 1500 "Storage1r3c0" (know [isUe] ++ on radioIdComes [] [keepsTwoRadioIds] ++ ends)
  ++ story 1600 "Storage1r4c0" (know [isUe, otherVersion] ++ on radioIdComes [dropsRadioIds] ++ ends)
  ++ story 1700 "Storage1r5c0" (know [isUe] ++ on storesSnpnMm ([tiesModesToAccess] ++ snpnParameters.map storesForSnpn ++ snpnProvider.map tiesToProvider) ++ ends)
  ++ story 1800 "Storage1r5c1" (know [isUe, bySnpnEntry, entryHasIdentifier] ++ on storesSnpnMm [tiesToEntry] ++ ends)
  ++ story 1900 "Storage1r5c2" (know [isUe, bySnpnEntry, usimValid] ++ lack [entryHasIdentifier] ++ on storesSnpnMm [tiesToUsim] ++ ends)
  ++ story 2000 "Storage1r5c3" (know [isUe, byPlmnSubscription] ++ lack [bySnpnEntry] ++ on storesSnpnMm [tiesToPlmnSubscription] ++ ends)
  ++ story 2100 "Storage1r6c0" (know [isUe] ++ on storesSnpnMm (snpnShould.map storesForSnpn) ++ ends)
  ++ story 2200 "Storage1r7c0" (know [isUe] ++ on storesSnpnMm (snpnOptional.map storesForSnpn) ++ ends)
  ++ story 2300 "Storage1r8c0" (know [isUe] ++ on storesOnboardingMm (onboardingParameters.map storesForOnboarding) ++ ends)

def storage1Subject : Subject where
  title := "What the UE stores of 5GMM, and where, part 2"
  members := [⟨kausfMayGo.watch⟩, ⟨contextRecords.watch⟩, ⟨radioIdsKept.watch⟩, ⟨radioIdsOnce.watch⟩, ⟨radioIdsMayGo.watch⟩, ⟨snpnKeepsMm.watch⟩, ⟨snpnShouldKeepMm.watch⟩, ⟨snpnMayKeepMm.watch⟩, ⟨onboardingKeepsMm.watch⟩]
  scenario := storage1Scenario
  together := Or.inr (by decide +kernel)

def storage2Scenario : List Event :=
  story 1000 "Storage2r0c0" (know [isUe, byPlmnSubscription] ++ lack [bySnpnEntry, supiMatches] ++ on usesSnpnMm (snpnParameters.map dropsParameter) ++ ends)
  ++ story 1100 "Storage2r1c0" (know [isUe, byPlmnSubscription] ++ lack [bySnpnEntry, supiMatches] ++ on usesSnpnMm [] (snpnParameters.map usesParameter) ++ ends)
  ++ story 1200 "Storage2r1c1" (know [isUe, bySnpnEntry] ++ lack [entryIdentifierMatches, usimIdentifierMatches] ++ on usesSnpnMm [] (snpnParameters.map usesParameter) ++ ends)
  ++ story 1300 "Storage2r1c2" (know [isUe] ++ lack [inProviderNetwork, inProviderEquivalent] ++ on usesSnpnMm [] (snpnEquivalent.map usesParameter) ++ ends)
  ++ story 1400 "Storage2r1c3" (know [isUe] ++ lack [inProviderNetwork] ++ on usesSnpnMm [] (ownPlmnParameters.map usesParameter) ++ ends)
  ++ story 1500 "Storage2r2c0" (know [isUe] ++ on snpnRadioIdComes [holds16RadioIds, tiesRadioConfiguration] ++ ends)
  ++ story 1600 "Storage2r2c1" (know [isUe, sameCombination] ++ on snpnRadioIdComes [replacesRadioId] ++ ends)
  ++ story 1700 "Storage2r3c0" (know [isUe] ++ on snpnRadioIdComes [] [keepsTwoRadioIds] ++ ends)
  ++ story 1800 "Storage2r4c0" (know [isUe, otherVersion] ++ on snpnRadioIdComes [dropsRadioIds] ++ ends)

def storage2Subject : Subject where
  title := "What the UE stores of 5GMM, and where, part 3"
  members := [⟨snpnOtherSupiDrops.watch⟩, ⟨snpnOtherUsesNot.watch⟩, ⟨snpnRadioIdsKept.watch⟩, ⟨snpnRadioIdsOnce.watch⟩, ⟨snpnRadioIdsMayGo.watch⟩]
  scenario := storage2Scenario
  together := Or.inr (by decide +kernel)

theorem usimKeepsMm_or_meKeepsMm : Apart usimKeepsMm meKeepsMm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem usimKeepsMm_or_meShouldKeepMm : Apart usimKeepsMm meShouldKeepMm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem usimKeepsMm_or_meMayKeepMm : Apart usimKeepsMm meMayKeepMm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem usimKeepsMm_or_emergencyKeepsNothing : Apart usimKeepsMm emergencyKeepsNothing := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem usimKeepsMm_or_emergencyKeepsForNow : Apart usimKeepsMm emergencyKeepsForNow := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem meKeepsMm_or_meShouldKeepMm : Apart meKeepsMm meShouldKeepMm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem meKeepsMm_or_meMayKeepMm : Apart meKeepsMm meMayKeepMm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem meKeepsMm_or_emergencyKeepsNothing : Apart meKeepsMm emergencyKeepsNothing := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem meKeepsMm_or_emergencyKeepsForNow : Apart meKeepsMm emergencyKeepsForNow := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem meShouldKeepMm_or_meMayKeepMm : Apart meShouldKeepMm meMayKeepMm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem meShouldKeepMm_or_emergencyKeepsNothing : Apart meShouldKeepMm emergencyKeepsNothing := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem meShouldKeepMm_or_emergencyKeepsForNow : Apart meShouldKeepMm emergencyKeepsForNow := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem meMayKeepMm_or_emergencyKeepsNothing : Apart meMayKeepMm emergencyKeepsNothing := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem meMayKeepMm_or_emergencyKeepsForNow : Apart meMayKeepMm emergencyKeepsForNow := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem emergencyKeepsNothing_or_emergencyKeepsForNow : Apart emergencyKeepsNothing emergencyKeepsForNow := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem otherSupiDrops_or_otherSupiUsesNot : Apart otherSupiDrops otherSupiUsesNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem radioIdsKept_or_radioIdsOnce : Apart radioIdsKept radioIdsOnce := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem radioIdsKept_or_radioIdsMayGo : Apart radioIdsKept radioIdsMayGo := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem radioIdsOnce_or_radioIdsMayGo : Apart radioIdsOnce radioIdsMayGo := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem snpnKeepsMm_or_snpnShouldKeepMm : Apart snpnKeepsMm snpnShouldKeepMm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem snpnKeepsMm_or_snpnMayKeepMm : Apart snpnKeepsMm snpnMayKeepMm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem snpnShouldKeepMm_or_snpnMayKeepMm : Apart snpnShouldKeepMm snpnMayKeepMm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem snpnOtherSupiDrops_or_snpnOtherUsesNot : Apart snpnOtherSupiDrops snpnOtherUsesNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem snpnRadioIdsKept_or_snpnRadioIdsOnce : Apart snpnRadioIdsKept snpnRadioIdsOnce := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem snpnRadioIdsKept_or_snpnRadioIdsMayGo : Apart snpnRadioIdsKept snpnRadioIdsMayGo := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem snpnRadioIdsOnce_or_snpnRadioIdsMayGo : Apart snpnRadioIdsOnce snpnRadioIdsMayGo := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
