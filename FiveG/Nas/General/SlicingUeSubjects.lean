import FiveG.Nas.General.SlicingUe
import FiveG.Nas.Story

/-! The subjects of what the UE does with the NSSAIs it receives and requests (24.501 4.6.1, 4.6.2.1) -/
namespace FiveG.Nas

def genSlicingUe0Scenario : List Event :=
  story 1000 "Sli0r0c0" (know [isUe, getsAllowed] ++ on ueGetsSliceLists [allowedPerAccess] ++ ends)
  ++ story 1100 "Sli0r0c1" (know [isUe, getsRejectedRa] ++ lack [noValidArea] ++ on ueGetsSliceLists [rejectedRaPerAccess] ++ ends)
  ++ story 1200 "Sli0r0c2" (know [isUe, getsRejectedRa, noValidArea] ++ on ueGetsSliceLists [rejectedRaForItsTa] ++ ends)
  ++ story 1300 "Sli0r0c3" (know [isUe, getsPending] ++ on ueGetsSliceLists [pendingBothAccesses] ++ ends)
  ++ story 1400 "Sli0r0c4" (know [isUe, getsRejectedPlmn] ++ on ueGetsSliceLists [rejectedPlmnWhole] ++ ends)
  ++ story 1500 "Sli0r0c5" (know [isUe, getsRejectedNssaa] ++ on ueGetsSliceLists [rejectedNssaaWhole] ++ ends)
  ++ story 1600 "Sli0r0c6" (know [isUe, getsRejectedMax] ++ on ueGetsSliceLists [rejectedMaxPlmnAccess] ++ ends)
  ++ story 1700 "Sli0r0c7" (know [isUe, getsAlternative] ++ on ueGetsSliceLists [alternativePerAccess] ++ ends)
  ++ story 1800 "Sli0r0c8" (know [isUe, getsPartAllowed] ++ on ueGetsSliceLists [partialFor3gppArea] ++ ends)
  ++ story 1900 "Sli0r0c9" (know [isUe, getsPartRejected] ++ on ueGetsSliceLists [partialFor3gppArea] ++ ends)
  ++ story 2000 "Sli0r1c0" (know [isUe, getsAllowed, areaWithEquivalents] ++ on ueGetsSliceLists [appliesToEquivalentsInArea] ++ ends)
  ++ story 2100 "Sli0r1c1" (know [isUe, getsRejectedRa, areaWithEquivalents] ++ on ueGetsSliceLists [appliesToEquivalentsInArea] ++ ends)
  ++ story 2200 "Sli0r1c2" (know [isUe, getsRejectedNssaa, areaWithEquivalents] ++ on ueGetsSliceLists [appliesToEquivalentsInArea] ++ ends)
  ++ story 2300 "Sli0r1c3" (know [isUe, getsRejectedMax, areaWithEquivalents] ++ on ueGetsSliceLists [appliesToEquivalentsInArea] ++ ends)
  ++ story 2400 "Sli0r1c4" (know [isUe, getsPending, areaWithEquivalents] ++ on ueGetsSliceLists [appliesToEquivalentsInArea] ++ ends)
  ++ story 2500 "Sli0r2c0" (know [isUe, notImsiPlmn, mappedMissing] ++ on ueGetsSliceLists [setsMappedLocally] ++ ends)
  ++ story 2600 "Sli0r2c1" (know [isUe, rejectedWithoutMapped] ++ on ueGetsSliceLists [setsMappedLocally] ++ ends)
  ++ story 2700 "Sli0r3c0" (know [isUe, getsAllowed] ++ on ueGetsSliceLists [keepsAllowedUntilNew] ++ ends)
  ++ story 2800 "Sli0r4c0" (know [isUe, t3526ForMaxReject] ++ on t3526Expiry [removesFromMaxRejected] ++ ends)
  ++ story 2900 "Sli0r5c0" (know [isUe, t3526Runs] ++ on leavesMaxRejected [stopsSliceT3526] ++ ends)
  ++ story 3000 "Sli0r6c0" (know [isUe, t3526Runs] ++ on selectsEpcCell [] [stopsSliceT3526] ++ ends)
  ++ story 3100 "Sli0r7c0" (know [isUe, hasConfiguredNssai] ++ lack [periodicUpdating, forOnboarding, nbN1QuietUpdate] ++ on ueRegistersSlices [sendsRequested] ++ ends)
  ++ story 3200 "Sli0r7c1" (know [isUe, hasAllowedNssai] ++ lack [periodicUpdating, forOnboarding, nbN1QuietUpdate] ++ on ueRegistersSlices [sendsRequested] ++ ends)
  ++ story 3300 "Sli0r7c2" (know [isUe, hasDefaultConfigured] ++ lack [hasConfiguredNssai, hasAllowedNssai, periodicUpdating, forOnboarding, nbN1QuietUpdate] ++ on ueRegistersSlices [sendsRequested] ++ ends)

def genSlicingUe0Subject : Subject where
  title := "What the UE does with the NSSAIs it receives and requests, part 1"
  members := [⟨appliesSliceLists.watch⟩, ⟨listsCoverEquivalents.watch⟩, ⟨setsMissingMapped.watch⟩, ⟨allowedValidUntilNew.watch⟩, ⟨mayDropMaxRejectedAtExpiry.watch⟩, ⟨stopsT3526OnRemoval.watch⟩, ⟨keepsT3526InEpc.watch⟩, ⟨sendsRequestedNssai.watch⟩]
  scenario := genSlicingUe0Scenario
  together := Or.inr (by decide +kernel)

def genSlicingUe1Scenario : List Event :=
  story 1000 "Sli1r0c0" (know [isUe, nbN1QuietUpdate] ++ on ueRegistersSlices [] [sendsRequested] ++ ends)
  ++ story 1100 "Sli1r0c1" (know [isUe, forOnboarding] ++ on ueRegistersSlices [] [sendsRequested] ++ ends)
  ++ story 1200 "Sli1r1c0" (know [isUe, gotMapped] ++ on ueRegistersSlices [givesMappedForRequested] ++ ends)
  ++ story 1300 "Sli1r2c0" (know [isUe, withPending] ++ on ueRegistersSlices [] [requestsPendingSlice] ++ ends)
  ++ story 1400 "Sli1r3c0" (know [isUe, withPending, wantsMoreSlices, keepsUsingAllowed] ++ on ueRegistersSlices [requestsNewWithAllowed] ++ ends)
  ++ story 1500 "Sli1r4c0" (know [isUe, mappedOnlyLocal] ++ on ueWritesSlice [usesSliceAsReceived] ++ ends)
  ++ story 1600 "Sli1r5c0" (know [isUe] ++ on ueWantsOtherSlices [changesSlicesByRegistration] ++ ends)
  ++ story 1700 "Sli1r6c0" (know [isUe, allowedForEquivalents] ++ on ueOutsideAllowedArea [usesAllowedOfArea] ++ ends)

def genSlicingUe1Subject : Subject where
  title := "What the UE does with the NSSAIs it receives and requests, part 2"
  members := [⟨noRequestedNssai.watch⟩, ⟨givesMappedWithRequested.watch⟩, ⟨pendingNotRequested.watch⟩, ⟨keepsAllowedInNewRequest.watch⟩, ⟨usesReceivedSlice.watch⟩, ⟨mayChangeSlices.watch⟩, ⟨mayUseAllowedOfArea.watch⟩]
  scenario := genSlicingUe1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
