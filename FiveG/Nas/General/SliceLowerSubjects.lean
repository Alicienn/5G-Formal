import FiveG.Nas.General.SliceLower
import FiveG.Nas.Story

/-! The subjects of what the NAS layer gives the lower layers about network slices (24.501 4.6.2.3, 4.6.2.6) -/
namespace FiveG.Nas

def genSliceLower0Scenario : List Event :=
  story 1000 "Sli0r0c0" (know [isUe, modeA, byInitialReg] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerRequested] ++ ends)
  ++ story 1100 "Sli0r0c1" (know [isUe, modeB, byInitialReg] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerRequested] ++ ends)
  ++ story 1200 "Sli0r0c2" (know [isUe, modeC, byInitialReg] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerRequested] ++ ends)
  ++ story 1300 "Sli0r0c3" (know [isUe, modeA, byMobilityOther] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerRequested] ++ ends)
  ++ story 1400 "Sli0r0c4" (know [isUe, modeB, byMobilityOther] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerRequested] ++ ends)
  ++ story 1500 "Sli0r0c5" (know [isUe, modeC, byMobilityOther] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerRequested] ++ ends)
  ++ story 1600 "Sli0r0c6" (know [isUe, modeA, byMobilityGn] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerAllowed] ++ ends)
  ++ story 1700 "Sli0r0c7" (know [isUe, modeB, byMobilityGn] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerAllowed] ++ ends)
  ++ story 1800 "Sli0r0c8" (know [isUe, modeA, byPeriodic] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerAllowed] ++ ends)
  ++ story 1900 "Sli0r0c9" (know [isUe, modeB, byPeriodic] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerAllowed] ++ ends)
  ++ story 2000 "Sli0r0c10" (know [isUe, modeA, byServiceRequest] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerAllowed] ++ ends)
  ++ story 2100 "Sli0r0c11" (know [isUe, modeB, byServiceRequest] ++ lack [byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerSessionSlices] ++ ends)
  ++ story 2200 "Sli0r0c12" (know [isUe, modeNone, toNewNetwork] ++ lack [via3gpp, byEmergencyOrDereg, forOnboarding] ++ on ueSendsInitialIdle [givesLowerRequested] ++ ends)
  ++ story 2300 "Sli0r1c0" (know [isUe, modeD] ++ on ueSendsInitialIdle [] [givesLowerNssai] ++ ends)
  ++ story 2400 "Sli0r1c1" (know [isUe, modeC, byMobilityGn] ++ on ueSendsInitialIdle [] [givesLowerNssai] ++ ends)
  ++ story 2500 "Sli0r1c2" (know [isUe, modeC, byPeriodic] ++ on ueSendsInitialIdle [] [givesLowerNssai] ++ ends)
  ++ story 2600 "Sli0r1c3" (know [isUe, modeC, byServiceRequest] ++ on ueSendsInitialIdle [] [givesLowerNssai] ++ ends)
  ++ story 2700 "Sli0r1c4" (know [isUe, byEmergencyOrDereg] ++ on ueSendsInitialIdle [] [givesLowerNssai] ++ ends)
  ++ story 2800 "Sli0r1c5" (know [isUe, forOnboarding] ++ on ueSendsInitialIdle [] [givesLowerNssai] ++ ends)
  ++ story 2900 "Sli0r1c6" (know [isUe, modeNone, toNewNetwork, via3gpp] ++ on ueSendsInitialIdle [] [givesLowerNssai] ++ ends)
  ++ story 3000 "Sli0r1c7" (know [isUe, modeNone, afterS1ToN1, via3gpp] ++ on ueSendsInitialIdle [] [givesLowerNssai] ++ ends)
  ++ story 3100 "Sli0r1c8" (know [isUe] ++ on ueSendsInitialIdle [] [givesLowerMappedHome] ++ ends)
  ++ story 3200 "Sli0r2c0" (know [isUe, acceptHasMode] ++ on ueGetsInclusionMode [storesIndicatedMode] ++ ends)
  ++ story 3300 "Sli0r2c1" (know [isUe, defaultModeC] ++ lack [acceptHasMode] ++ on ueGetsInclusionMode [storesModeC] ++ ends)
  ++ story 3400 "Sli0r2c2" (know [isUe, over3gppOrTrusted] ++ lack [acceptHasMode, defaultModeC] ++ on ueGetsInclusionMode [storesModeD] ++ ends)
  ++ story 3500 "Sli0r2c3" (know [isUe] ++ lack [acceptHasMode, defaultModeC, over3gppOrTrusted] ++ on ueGetsInclusionMode [storesModeB] ++ ends)
  ++ story 3600 "Sli0r3c0" (know [isNetwork] ++ on nwAcceptsWithMode [indicatesInclusionMode] ++ ends)
  ++ story 3700 "Sli0r4c0" (know [isUe, nsagHeld] ++ on ueFeedsLowerSlices [givesLowerNsag] ++ ends)
  ++ story 3800 "Sli0r4c1" (know [isUe] ++ on ueFeedsLowerSlices [givesLowerSlicesForReselection] ++ ends)
  ++ story 3900 "Sli0r4c2" (know [isUe, attemptIdleOrInactive, attemptByRegistration] ++ on ueFeedsLowerSlices [givesAttemptRequested] ++ ends)
  ++ story 4000 "Sli0r4c3" (know [isUe, attemptIdleOrInactive, attemptByService] ++ on ueFeedsLowerSlices [givesAttemptSessionNssai] ++ ends)
  ++ story 4100 "Sli0r4c4" (know [isUe, attemptIdleOrInactive, attemptForSession] ++ on ueFeedsLowerSlices [givesAttemptSessionSlice] ++ ends)
  ++ story 4200 "Sli0r4c5" (know [isUe, attemptIdleOrInactive, attemptWithoutSlice] ++ on ueFeedsLowerSlices [givesAttemptNoSlice] ++ ends)
  ++ story 4300 "Sli0r4c6" (know [isUe, attemptIdleOrInactive] ++ lack [attemptByRegistration, attemptByService, attemptForSession, attemptWithoutSlice] ++ on ueFeedsLowerSlices [givesAttemptAllowed] ++ ends)
  ++ story 4400 "Sli0r5c0" (know [isNetwork] ++ on nwGivesNsag [nsagSlicesInConfigured] ++ ends)
  ++ story 4500 "Sli0r6c0" (know [isUe, nsagWithoutTais] ++ on ueUsesNsag [nsagValidInNetwork] ++ ends)

def genSliceLower0Subject : Subject where
  title := "What the NAS layer gives the lower layers about network slices, part 1"
  members := [⟨nssaiByInclusionMode.watch⟩, ⟨noNssaiToLower.watch⟩, ⟨storesInclusionMode.watch⟩, ⟨mayIndicateInclusionMode.watch⟩, ⟨feedsLowerSlices.watch⟩, ⟨nsagContents.watch⟩, ⟨nsagValidWithoutTais.watch⟩]
  scenario := genSliceLower0Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
